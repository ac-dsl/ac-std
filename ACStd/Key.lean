/-
# Key resources (`KEY`, `KEY_ABORT`)

Two standard ideal secret-key resources, written once for every model `C`:

* **`KEY K`**: a pre-shared uniform key, always available to Alice and Bob (`A.Read`, `B.Read`),
  unreachable by Eve (auto-blocked by `KEY.skip`). Used by classical/quantum one-time pads and
  key truncation.
* **`KEY_ABORT K`**: a constructible (QKD-style) secret key (Portmann–Renner, *Rev. Mod. Phys.* 94,
  2022, §IV). Alice and Bob start and ask for the key (`Start`, `Get => Option K`); Eve sees who
  started and asked since she last looked, and decides once per party whether they receive the key
  (she can make key distribution abort, never make it lie). Built by BB84 and future QKD protocols
  (E91, BBM92, …), and consumed by `otp_abort` (`ac-otp`).
-/
import ACLang

open AcSpec ACLang CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace ACStd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [AC.Model C]
  [ACLang.Classical C]

model C

/-! ## Pre-shared static key -/

resource KEY (K : Type) where
  -- A uniform pre-shared key, drawn when the resource is prepared; Alice and Bob read it.
  interface A : Read => Value K
  interface B : Read => Value K
  state k : K <-$ uniform K
  rule read (i in {A, B}): on i.Read do reply i.Value k

/-! ## Constructible (QKD-style) abortable key -/

/-- Control-plane flags of `KEY_ABORT` and `SEC_ABORT`: who has started, Eve's one-time delivery
decisions, and what happened since Eve last looked. Bundled into one record so every model holds it
in a single register and protocols sharing `KEY_ABORT` never split unrelated flags. -/
structure KeyFlags where
  startedA  : Bool        := false
  startedB  : Bool        := false
  forA      : Option Bool := none
  forB      : Option Bool := none
  newStartA : Bool        := false
  newGetA   : Bool        := false
  newStartB : Bool        := false
  newGetB   : Bool        := false
  deriving DecidableEq

/-- Equivalence of `KeyFlags` with a tuple of `Bool` and `Option Bool`, so every model holds it. -/
def KeyFlags.equivTuple :
    KeyFlags ≃ Bool × Bool × Option Bool × Option Bool × Bool × Bool × Bool × Bool where
  toFun f := (f.startedA, f.startedB, f.forA, f.forB, f.newStartA, f.newGetA, f.newStartB, f.newGetB)
  invFun p :=
    { startedA := p.1, startedB := p.2.1, forA := p.2.2.1, forB := p.2.2.2.1,
      newStartA := p.2.2.2.2.1, newGetA := p.2.2.2.2.2.1, newStartB := p.2.2.2.2.2.2.1,
      newGetB := p.2.2.2.2.2.2.2 }
  left_inv f := by cases f; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _, _, _⟩; rfl

instance : CanHold C KeyFlags := CanHold.ofEquiv KeyFlags.equivTuple.symm

namespace KeyFlags

def startA (f : KeyFlags) : KeyFlags := { f with startedA := true, newStartA := true }
def startB (f : KeyFlags) : KeyFlags := { f with startedB := true, newStartB := true }

/-- Alice asks for the key: returns `(releasedToAlice, f')`. -/
def getA (f : KeyFlags) : Bool × KeyFlags :=
  if !f.startedA then (false, f)
  else (f.forA == some true, { f with newGetA := true })

/-- Bob asks for the key: returns `(releasedToBob, f')`. -/
def getB (f : KeyFlags) : Bool × KeyFlags :=
  if !f.startedB then (false, f)
  else (f.forB == some true, { f with newGetB := true })

/-- Eve observes what happened since she last looked, clearing the delta flags. -/
def look (f : KeyFlags) : (Bool × Bool × Bool × Bool) × KeyFlags :=
  ((f.newStartA, f.newGetA, f.newStartB, f.newGetB),
    { f with newStartA := false, newGetA := false, newStartB := false, newGetB := false })

/-- Eve's one-time decision for Alice. -/
def toAlice (f : KeyFlags) (ok : Bool) : KeyFlags :=
  { f with forA := f.forA.or (some ok) }

/-- Eve's one-time decision for Bob. -/
def toBob (f : KeyFlags) (ok : Bool) : KeyFlags :=
  { f with forB := f.forB.or (some ok) }

end KeyFlags

resource KEY_ABORT (K : Type) where
  -- A constructible secret key for Alice and Bob (e.g. built by QKD).
  -- Each of them starts, then asks for the key. Whoever gets it gets the same key, drawn uniformly
  -- at random, and Eve learns nothing about it.
  -- Eve decides, once for each of them, whether they get it: she can always make key distribution
  -- fail, never make it lie. She sees who has started, and who has asked for the key after
  -- starting, since she last looked.
  interface A
    Start => Started
    Get   => Key (Option K)
  interface B
    Start => Started
    Get   => Key (Option K)
  interface E
    Look         => Seen (Bool × Bool × Bool × Bool)
    ToAlice Bool => Done
    ToBob Bool   => Done

  state key   : K        <-$ uniform K
  state flags : KeyFlags := {}

  rule startA: on A.Start do
    flags := flags.startA
    reply A.Started
  rule startB: on B.Start do
    flags := flags.startB
    reply B.Started
  rule getA: on A.Get do
    let (ok, f') := flags.getA
    flags := f'
    reply A.Key (if ok then some key else none)
  rule getB: on B.Get do
    let (ok, f') := flags.getB
    flags := f'
    reply B.Key (if ok then some key else none)
  rule look: on E.Look do
    let (seen, f') := flags.look
    flags := f'
    reply E.Seen seen
  rule toAlice: on E.ToAlice ok do
    flags := flags.toAlice ok
    reply E.Done
  rule toBob: on E.ToBob ok do
    flags := flags.toBob ok
    reply E.Done

/-- Round-tracking state for the benign QKD key blocker (`releaseKey` / `deliverSecAbort`). -/
structure ReleaseState where
  aliceSent   : Bool := false
  arrived     : Bool := false
  bobMeasured : Bool := false
  baDone      : Bool := false
  answered    : Bool := false
  abDone      : Bool := false
  judged      : Bool := false
  toAlice     : Bool := false
  toBob       : Bool := false
  deriving DecidableEq

/-- Equivalence of `ReleaseState` with a 9-tuple of `Bool`s, so every model can hold it. -/
def ReleaseState.equivTuple :
    ReleaseState ≃ Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool × Bool where
  toFun s := (s.aliceSent, s.arrived, s.bobMeasured, s.baDone, s.answered, s.abDone, s.judged,
    s.toAlice, s.toBob)
  invFun p :=
    { aliceSent := p.1, arrived := p.2.1, bobMeasured := p.2.2.1, baDone := p.2.2.2.1,
      answered := p.2.2.2.2.1, abDone := p.2.2.2.2.2.1, judged := p.2.2.2.2.2.2.1,
      toAlice := p.2.2.2.2.2.2.2.1, toBob := p.2.2.2.2.2.2.2.2 }
  left_inv s := by cases s; rfl
  right_inv p := by rcases p with ⟨_, _, _, _, _, _, _, _, _⟩; rfl

instance : CanHold C ReleaseState := CanHold.ofEquiv ReleaseState.equivTuple.symm

/-- One benign `Flush` round: advance delivery flags from `(sA, gA, sB, gB)` and report whether
to fire `E.ToBob true` and `E.ToAlice true`. -/
def releaseStep (st : ReleaseState) (seen : Bool × Bool × Bool × Bool) :
    ReleaseState × Bool × Bool :=
  let (sA, gA, sB, gB) := seen
  let aliceSent   := st.aliceSent || sA
  let bobMeasured := st.bobMeasured || (sB && st.arrived)
  let answered    := st.answered || (gA && st.baDone)
  let judged      := st.judged || (gB && st.abDone)
  let arrived     := st.arrived || aliceSent
  let baDone      := st.baDone || bobMeasured
  let abDone      := st.abDone || answered
  let fireBob     := abDone && !st.toBob
  let fireAlice   := judged && !st.toAlice
  let toBob       := st.toBob || fireBob
  let toAlice     := st.toAlice || fireAlice
  ({ aliceSent, arrived, bobMeasured, baDone, answered, abDone, judged, toAlice, toBob },
    fireBob, fireAlice)

-- Nobody attacking: Eve releases the key once the interactive rounds complete.
-- Each `Flush` advances one round: Alice's start reaches Bob, Bob's start reaches Alice,
-- Alice's get reaches Bob (releasing Bob's key), Bob's get reaches Alice (releasing Alice's key).
blocking releaseKey (K : Type) for E of KEY_ABORT K :=
  interface out : Flush => Done
  state st : ReleaseState := {}
  on out.Flush =>
    seen <- E.Look
    let (st', fireBob, fireAlice) := releaseStep st seen
    st := st'
    when fireBob: E.ToBob true
    when fireAlice: E.ToAlice true
    reply out.Done

end ACStd

end

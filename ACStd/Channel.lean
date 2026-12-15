/-
# Channel resources (`AUTH1`, `AUTH1_BA`, `SEC1`, `SEC_ABORT`, `WIRE`, `CHANNEL`)

Standard classical communication resources, written once for every model `C`:

* **One-shot channels** (finite-state, usable in both `KlPMF` and `QSys`):
  - `AUTH1 M` / `AUTH1_BA M`: one-shot authenticated classical channel (A→B and B→A). Eve reads the
    message and decides whether/when to deliver it, without modifying or forging it.
  - `SEC1 M`: one-shot secure channel (from a pre-shared key). Eve learns only whether a message
    was sent and decides whether/when to deliver it.
  - `SEC_ABORT M`: one-shot secure channel built over a QKD-style abortable key (`KEY_ABORT`).
    Alice and Bob drive key agreement (`KeyStart`, then `Send`/`Receive`); Eve sees key-agreement
    progress and whether a ciphertext was sent, and controls key and ciphertext delivery.
* **Multi-shot channels** (for models holding `List`/`Nat`, such as `KlPMF`):
  - `WIRE T`: insecure multi-shot wire (Eve reads everything and injects arbitrary items).
  - `CHANNEL M`: multi-shot authenticated channel (Eve sees all messages and controls delivery,
    reordering, replay, or duds, but cannot forge unsent messages).
-/
import ACLang
import ACStd.Key

open AcSpec ACLang CategoryTheory MonoidalCategory

universe v u

noncomputable section

namespace ACStd

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C] [AC.Model C]
  [ACLang.Classical C]

model C

/-! ## One-shot authenticated channels -/

resource AUTH1 (M : Type) where
  -- One-shot authenticated classical channel (Alice → Bob).
  -- Eve reads the message and decides whether and when Bob receives it; she cannot alter or forge it.
  interface A : Send M => Sent
  interface B : Receive => Got (Option M)
  interface E
    Read    => Message (Option M)
    Deliver => Done

  state sent      : Option M := none
  state delivered : Bool     := false

  rule send:    on A.Send m do sent := sent.or (some m)
                               reply A.Sent
  rule receive: on B.Receive do reply B.Got (if delivered then sent else none)
  rule read:    on E.Read do reply E.Message sent
  rule deliver: on E.Deliver do delivered := delivered || sent.isSome
                                reply E.Done

-- Nobody attacking: a flush delivers what was sent.
blocking deliver1 (M : Type) for E of AUTH1 M :=
  interface out : Flush => Done
  on out.Flush =>
    E.Deliver
    reply out.Done

resource AUTH1_BA (M : Type) where
  -- One-shot authenticated classical channel (Bob → Alice): the mirror of `AUTH1`.
  interface A : Receive => Got (Option M)
  interface B : Send M => Sent
  interface E
    Read    => Message (Option M)
    Deliver => Done

  state sent      : Option M := none
  state delivered : Bool     := false

  rule send:    on B.Send m do sent := sent.or (some m)
                               reply B.Sent
  rule receive: on A.Receive do reply A.Got (if delivered then sent else none)
  rule read:    on E.Read do reply E.Message sent
  rule deliver: on E.Deliver do delivered := delivered || sent.isSome
                                reply E.Done

-- Nobody attacking: a flush delivers what was sent (Bob → Alice).
blocking deliver1BA (M : Type) for E of AUTH1_BA M :=
  interface out : Flush => Done
  on out.Flush =>
    E.Deliver
    reply out.Done

/-! ## One-shot secure channels -/

resource SEC1 (M : Type) where
  -- One-shot secure channel: Eve sees only whether something was sent, and decides delivery.
  interface A : Send M => Sent
  interface B : Receive => Got (Option M)
  interface E
    Read    => Seen Bool
    Deliver => Done

  state msg       : Option M := none
  state delivered : Bool     := false

  rule send:    on A.Send m do msg := msg.or (some m)
                               reply A.Sent
  rule receive: on B.Receive do reply B.Got (if delivered then msg else none)
  rule read:    on E.Read do reply E.Seen msg.isSome
  rule deliver: on E.Deliver do delivered := delivered || msg.isSome
                                reply E.Done

-- Nobody attacking: a flush delivers.
blocking deliverSec1 (M : Type) for E of SEC1 M :=
  interface out : Flush => Done
  on out.Flush =>
    E.Deliver
    reply out.Done

resource SEC_ABORT (M : Type) where
  -- One-shot secure channel built over a QKD-style abortable key (`KEY_ABORT`).
  -- Alice and Bob drive key agreement (`KeyStart`, and retrying `Send`/`Receive`), then Alice
  -- sends once she obtains the key (`Sent true`) and Bob receives once he has the key and Eve
  -- delivers the ciphertext. Eve learns only key-agreement progress and whether Alice sent.
  interface A
    KeyStart => Started
    Send M   => Sent Bool
  interface B
    KeyStart => Started
    Receive  => Got (Option M)
  interface E
    Look         => Seen (Bool × Bool × Bool × Bool)
    ToAlice Bool => Done
    ToBob Bool   => Done
    Read         => Seen Bool
    Deliver      => Done

  state flags     : KeyFlags := {}
  state msg       : Option M := none
  state delivered : Bool     := false

  rule startA: on A.KeyStart do
    flags := flags.startA
    reply A.Started
  rule startB: on B.KeyStart do
    flags := flags.startB
    reply B.Started
  rule send: on A.Send m do
    let (ok, f') := flags.getA
    flags := f'
    when not ok: reply A.Sent false
    msg := msg.or (some m)
    reply A.Sent true
  rule receive: on B.Receive do
    let (ok, f') := flags.getB
    flags := f'
    when not ok: reply B.Got none
    reply B.Got (if delivered then msg else none)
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
  rule read: on E.Read do
    reply E.Seen msg.isSome
  rule deliver: on E.Deliver do
    delivered := delivered || msg.isSome
    reply E.Done

-- Nobody attacking: each flush advances key-agreement rounds and delivers any sent ciphertext.
blocking deliverSecAbort (M : Type) for E of SEC_ABORT M :=
  interface out : Flush => Done
  state st : ReleaseState := {}
  on out.Flush =>
    seen <- E.Look
    let (st', fireBob, fireAlice) := releaseStep st seen
    st := st'
    when fireBob: E.ToBob true
    when fireAlice: E.ToAlice true
    E.Deliver
    reply out.Done

/-! ## Multi-shot classical channels (models holding `List` and `Nat`) -/

resource WIRE (T : Type) where
  -- An insecure wire: Alice puts items on it; Eve reads everything on it and decides what reaches
  -- Bob's inbox, including items Alice never put there.
  interface A : Put T => Done
  interface B : Take => Got (Option T)
  interface E
    Read     => Wire (List T)
    Inject T => Done
  state wire  : List T := []
  state inbox : List T := []
  rule put:    on A.Put x do wire := wire push x
                             reply A.Done
  rule read:   on E.Read do reply E.Wire wire
  rule inject: on E.Inject x do inbox := inbox push x
                                reply E.Done
  rule take:
    on B.Take
    do when inbox is empty: reply B.Got none
       let x := inbox head
       inbox := inbox tail
       reply B.Got (some x)

-- Nobody attacking: each `Flush` carries the next item on the wire to Bob.
blocking relayWire (T : Type) for E of WIRE T :=
  interface out : Flush => Done
  state n : Nat := 0
  on out.Flush =>
    w <- E.Read
    let p := w at n
    when p is none: reply out.Done
    E.Inject (p value)
    n := n + 1
    reply out.Done

resource CHANNEL (M : Type) where
  -- An authenticated channel, for any number of messages. Eve sees every message Alice sends and
  -- decides what Bob receives, and when: any message, any number of times, in any order, or a
  -- dud. Bob receives a message only if Alice has sent it by the time he receives it.
  interface A : Send M => Sent
  interface B : Receive => Got (Option M)
  interface E
    Read      => Messages (List M)
    Deliver M => Done
    Dud       => Done
  state sent  : List M          := []
  state inbox : List (Option M) := []
  rule send:    on A.Send m do sent := sent push m
                               reply A.Sent
  rule read:    on E.Read do reply E.Messages sent
  rule deliver: on E.Deliver m do inbox := inbox push (some m)
                                  reply E.Done
  rule dud:     on E.Dud do inbox := inbox push none
                            reply E.Done
  rule receive:
    on B.Receive
    do when inbox is empty: reply B.Got none
       let x := inbox head
       inbox := inbox tail
       when x is none: reply B.Got none
       let m := x value
       when m not in sent: reply B.Got none
       reply B.Got (some m)

-- Nobody attacking: each `Flush` hands Bob the next message Alice sent.
blocking quietChannel (M : Type) for E of CHANNEL M :=
  interface out : Flush => Done
  state n : Nat := 0
  on out.Flush =>
    ms <- E.Read
    let next := ms at n
    when next is none: reply out.Done
    E.Deliver (next value)
    n := n + 1
    reply out.Done

end ACStd

end

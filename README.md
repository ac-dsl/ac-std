# ac-std

Shared, **model-generic** Abstract Cryptography resources (`model C`, for any `[ACLang.Classical C]`)
used across protocol packages (`ac-otp`, `ac-schnorr`, `ac-bb84`, and future QKD/classical protocols).

**Status: v0.1.0.** Standard axioms only; no `sorry`.

## What is here

| Module | Resources & blockers |
|---|---|
| [`ACStd/Key.lean`](ACStd/Key.lean) | `KEY K` (pre-shared uniform key), `KeyFlags`, `KEY_ABORT K` (constructible abortable key with `Start`/`Get` and Eve's one-time `ToAlice`/`ToBob`), `ReleaseState`, `releaseStep`, `releaseKey` (benign blocker for `KEY_ABORT`) |
| [`ACStd/Channel.lean`](ACStd/Channel.lean) | `AUTH1 M` + `deliver1` (one-shot A → B authenticated channel), `AUTH1_BA M` + `deliver1BA` (one-shot B → A authenticated channel), `SEC1 M` + `deliverSec1` (one-shot secure channel), `SEC_ABORT M` + `deliverSecAbort` (abortable secure channel for QKD + OTP), `WIRE T` + `relayWire` (insecure wire), `CHANNEL M` + `quietChannel` (authenticated channel built from signatures) |

Because every resource is parameterized by `model C`, the same specification instantiates without
copying in both `ACClassical.KlPMF` and `ACQuantum.QSys`.

## Building

```
./build.sh
```

## Where it sits

```
ac-core  ←  ac-lang  ←  ac-std  ←  ac-otp (model C)
               ↑           ↑          ↑
          ac-classical ────┴──── ac-schnorr
               ↑                      ↑
          ac-quantum ←─ ac-qkd ←── ac-bb84
```

## Licence

Apache-2.0.

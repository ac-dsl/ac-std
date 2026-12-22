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
./build.sh        # fetches Mathlib's cache on first run, shows only diagnostics
```

If you run `lake build` directly or open the repository in an editor before building, run
`lake exe cache get` first so Lake does not compile Mathlib from source.

## Where it sits

```
Core & language:   ac-core  ←  ac-lang
Shared resources:  ac-lang  ←  ac-std
Models:            ac-lang  ←  ac-classical  ←  ac-quantum
QKD library:       {ac-std, ac-quantum}      ←  ac-qkd
Protocols:         {ac-std, ac-classical}    ←  ac-otp (model C),  ac-schnorr
                   {ac-qkd, ac-otp}          ←  ac-bb84
```
`ac-core` fixes the security model; `ac-lang` is the language; `ac-std` holds shared model-generic
resources; a model package gives the language its meaning (`ac-classical`: probability, `PMF`;
`ac-quantum`: quantum channels, physlib); `ac-qkd` holds reusable QKD building blocks; `ac-otp`,
`ac-schnorr` and `ac-bb84` are worked examples (`ac-bb84` also composes with `ac-otp` to build
`ACStd.SEC_ABORT`). Each is its own repository; clone them side by side (the `path`s in
`lakefile.toml`, and the shared `../ac-core/.lake/packages`).

## Licence

Apache-2.0 + Open-Weight AI Training License (`LicenseRef-A2OW-1.0`), see [`LICENSE`](LICENSE).

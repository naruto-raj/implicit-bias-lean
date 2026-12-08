# Statement reviews

The statements in `src/ImplicitBias/Spec/` were reviewed by a human and frozen before their proofs
were written. A frozen file may change only with a new review recorded here, together with its new
SHA-256. Proofs live in separate files and never touch the spec files.

| Milestone | File | SHA-256 at freeze | Commit | Reviewed by | Date |
|---|---|---|---|---|---|
| M1 | `src/ImplicitBias/Spec/M1.lean` | `11d2cd5f9c82efd6431b407f4ab848a4b3114392a55410d07b4e435b278cab85` | `0329af2` | Naveen Raj Govindaraj | 2026-12-07 |
| M1 (rev 1) | `src/ImplicitBias/Spec/M1.lean` | `f9de9f9484efe0afdcfe1f69334e9adee83ea4af2d4b9bfacb182cfc7662ecea` | `3cecaf7` | Naveen Raj Govindaraj | 2026-12-07 |
| M1 (rev 2) | `src/ImplicitBias/Spec/M1.lean` | `7a4d7af296fd2815ad1606c97ecc0c0bb0e37c937c47fada0710469bc322a276` | `7f6783c` | Naveen Raj Govindaraj | 2026-12-08 |
| M1 (rev 3) | `src/ImplicitBias/Spec/M1.lean` | `30c17cecd8aa5a26fac3fa3c869d28954acfb0617588da5b31152bcc5bec1b2d` | `9375e0d` | Naveen Raj Govindaraj | 2026-12-08 |
| M3a | `src/ImplicitBias/Spec/M3a.lean` | `12acd43eba67bbdb309fdcac75aebe162b7539da996634ecd8b11eea1a697595` | `5510b60` | Naveen Raj Govindaraj | 2026-12-08 |
| M3b | `src/ImplicitBias/Spec/M3b.lean` | `bea87a3e134f46d1ac709538ce8b6132346a23a9f36a34420b7400c0fefd6819` | `ab48c41` | Naveen Raj Govindaraj | 2026-12-08 |

The current files match the last row for each milestone: `sha256sum src/ImplicitBias/Spec/*.lean`.
Commit hashes refer to the development history and are given for the record.

## M1

Statements M1.0–M1.5 checked against the intended least-squares results. Step-size hypotheses are
products (`η * L ≤ 1`, `η * L < 2`), so there is no division-by-zero junk value.

* rev 1: `LinearMap.ker X` → `LinearMap.ker (X : E →ₗ[ℝ] F)` in five places, needed to compile.
  Same kernel; no statement changed.
* rev 2: `import Mathlib` → `import ImplicitBias.Imports` (specific Mathlib modules). Import line only.
* rev 3: statements restated as `Prop` definitions `M1_0` … `M1_5` (binders became `∀` and `→`, same
  order, same hypotheses); proofs moved to `ImplicitBias/M1/`; `Check.lean` ties each proof to its
  statement. Compared statement by statement: meaning unchanged.

## M3a

Statements M3a.0–M3a.3 reviewed. Data are signed samples `z i = -(y i) • x i`; the margin is
`inf_i -⟪w, z i⟫`; the max-margin direction is characterised directly (unit norm, maximal margin on the
unit ball), with no supremum or SVM duality. `NeZero n` avoids a junk average; the direction
`‖w t‖⁻¹ • w t` is used only with `w t ≠ 0` as a separate conclusion; `[FiniteDimensional ℝ V]` is
explicit on every statement. `‖z i‖ ≤ 1` is a normalisation (rescaling the data leaves `ū` unchanged);
`0 < η ≤ 1` matches the step-size condition for the exponential loss. Scope: exponential loss only,
`w 0 = 0`, no rate.

## M3b

Statements M3b.0–M3b.2 reviewed. Same data convention,
margin and max-margin direction as M3a, reused from `Spec/M3a.lean`. The logistic loss of a sample is
`log (1 + exp ⟪w, z i⟫)`; `1 + exp s > 0`, so neither the logarithm nor the division in the gradient meets
a junk value. Same hypotheses as M3a (`‖z i‖ ≤ 1`, separable, `w 0 = 0`, `0 < η ≤ 1`). Scope: logistic loss
only, no rate; a special case of Soudry et al. (2018), Theorem 3. Only change at freeze: header word
DRAFT → frozen.

## Proof status

This section records machine checks, not a human review of the proofs.

* Proved: M1.0–M1.5, M3a.0–M3a.3 and M3b.0–M3b.2 (every frozen statement). `src/ImplicitBias/Check.lean` has one
  `example` per statement, so the build fails if a proof stops matching its frozen statement.
* Axiom audit (`src/ImplicitBias/Audit.lean`): every main theorem depends only on `propext`,
  `Classical.choice` and `Quot.sound`. No `sorryAx`.
* Non-vacuity examples: `src/ImplicitBias/M1/NonVacuity.lean` and `src/ImplicitBias/M3a/NonVacuity.lean`.

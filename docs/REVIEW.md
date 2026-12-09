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
| M3c | `src/ImplicitBias/Spec/M3c.lean` | `632db521de2a6ef5168ab02f847ec6669138a150b2f7852c94961c3c5d07dd3f` | `f391394` | Naveen Raj Govindaraj | 2026-12-09 |
| M3d | `src/ImplicitBias/Spec/M3d.lean` | `8c2d7af5b482ed9cba45dae1f0cfd0b6e06975256329df59f9430ccd66b27265` | `07c0753` | Naveen Raj Govindaraj | 2026-12-09 |
| M3e | `src/ImplicitBias/Spec/M3e.lean` | `0549e16311e239b8f7e9b9bfa54b69f6d31d9d543767967de00f6393ecf41cb8` | `7bc5879` | Naveen Raj Govindaraj | 2026-12-09 |
| M3f | `src/ImplicitBias/Spec/M3f.lean` | `e1bfd4f775c6d6a0c2f01eb64963d1dbc81840033995b961d28d091b5bbeea6e` | `8ced690` | Naveen Raj Govindaraj | 2026-12-09 |
| M3g | `src/ImplicitBias/Spec/M3g.lean` | `0be4795b04c81499cfb88eb697613f89f2094aa5ace997029b9aeccebefed2ce` | `76146f2` | Naveen Raj Govindaraj | 2026-12-09 |
| M3h | `src/ImplicitBias/Spec/M3h.lean` | `60185de0ac649081f1ec46381124d4a70002aac46b091890a8365610c7fcc141` | `5b12e4f` | Naveen Raj Govindaraj | 2026-12-09 |
| M3i | `src/ImplicitBias/Spec/M3i.lean` | `b13fbe3d6a1c19199ec7170724d35313030eeaf050422fcb6dcc44e41ad477dc` | `7a7988d` | Naveen Raj Govindaraj | 2026-12-09 |
| M3j | `src/ImplicitBias/Spec/M3j.lean` | `f78ae9a3b2d66db03b2a40fce459bd37a36701b22a7780f6b13d3ec0fad033ea` | `ecb1f33` | Naveen Raj Govindaraj | 2026-12-09 |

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

## M3c

Statements M3c.0–M3c.6 reviewed. Same data convention, margin, max-margin direction and losses as M3a
and M3b. M3c.0 and M3c.1 are loss rates from `0`, stated as products `(1 + c t) * R ≤ 1` with the
constant written out (no division). `gdExpFrom` and `gdLogisticFrom` are gradient descent from an
arbitrary `w₀`; M3c.2 states that from `0` they are the iterations of M3a and M3b. For the exponential
loss the step condition from `w₀` is the product `η * expLoss z w₀ ≤ 1`, which is `η ≤ 1` at `w₀ = 0`;
for the logistic loss it stays `0 < η ≤ 1`. From an arbitrary start an early iterate can be `0`, so the
conclusion is "`w t ≠ 0` from some step on", not "for `t ≥ 1`". Scope: two losses, `‖z i‖ ≤ 1`, a rate for
the loss only, none for the direction; still a special case of Soudry et al. (2018), Theorem 3. Only
change at freeze: header words "DRAFT, not yet frozen" → "frozen".

## M3d

Statements M3d.0–M3d.3 reviewed and approved as written. Same definitions as M3c; no new ones. The
normalisation `‖z i‖ ≤ 1` is replaced by `‖z i‖ ≤ B` for an arbitrary real `B`, and the step conditions
become the products `η * B ^ 2 * expLoss z w₀ ≤ 1` (exponential loss) and `η * B ^ 2 ≤ 1` (logistic
loss); with `B = 1` these are M3c.3–M3c.6. Review points: the step conditions scale correctly (for the
exponential loss each per-sample change is at most `η B² R ≤ 1`; for the logistic loss the curvature is
at most `B²/4`); `B ≥ 0` is forced by the hypothesis, and `B = 0` admits no separable data, so `B` need
not be assumed positive. Scope: two losses, restricted step size, no rate for the direction; still a
special case of Soudry et al. (2018), Theorem 3. Only change at freeze: header words → "frozen".

## M3e

Statements M3e.0–M3e.3 reviewed. Logistic loss only; same definitions as M3c and M3d, no new ones. Data
with `‖z i‖ ≤ B` for an arbitrary real `B`, any starting point. M3e.0 and M3e.1 assume the product
`η * B ^ 2 * logisticLoss z w₀ ≤ 1` (small starting loss, no other bound on `η`); M3e.2 and M3e.3 assume
`η * B ^ 2 < 8`, a strict inequality. The constant `8` is `2 / (1/4)`: the averaged logistic loss has
curvature at most `B²/4`. Since `η B² ≤ 1` implies `η B² < 8`, M3e.2 and M3e.3 contain M3d.2 and M3d.3.
As in M3c and M3d the conclusion is "`w t ≠ 0` from some step on". Scope: one loss, no rate for the
direction; still a special case of Soudry et al. (2018), Theorem 3. Only change at freeze: header
words → "frozen".

## M3f

Statements M3f.0–M3f.2 reviewed. Logistic loss only; no new definitions. The norm bound of M3e is
replaced by any real `L` with `(n : ℝ)⁻¹ * ∑ i, ⟪v, z i⟫ ^ 2 ≤ L * ‖v‖ ^ 2` for all `v`, and the step
condition is the product `η * L < 8`, a strict inequality. The statements quantify over all valid `L`
and do not define the smallest one (`σ_max(Z)² / n`); the link to the paper's `σ_max` condition is made
in `docs/proof-M3f.md`, not in Lean. M3f.2 states that `L = B ^ 2` is valid when `‖z i‖ ≤ B`, so M3f.0
and M3f.1 contain M3e.2 and M3e.3. Scope: one loss, no rate for the direction; still a special case of
Soudry et al. (2018), Theorem 3. Only change at freeze: header words → "frozen".

## M3g

Statements M3g.0–M3g.5 and the class `IsTailLoss` reviewed and approved as written. New definitions:
`IsTailLoss`, `genLoss`, `gradGenLoss`, `gdGenFrom`; M3g.5 states that for `exp` and `log (1 + exp)` they
agree with the definitions of M3a to M3c. Class conditions checked by hand for `exp` with constants
`(1, 0, 1)` and for the logistic loss with `(1/2, 1, 1)`; sums stay in the class because `φ, φ' > 0`.
`φ'` is tied to `φ` by `HasDerivAt`, not `deriv`; the start and step conditions are products. Scope
accepted as stated: the starting point must already be in the tail (`2 c n R(w₀) ≤ 1`, which excludes
the logistic loss from `w₀ = 0`); for `exp` the step condition is `η R(w₀) ≤ 3/8`, stronger than M3c;
the tail exponent is fixed to 1; the class is not the class of Soudry et al. (2018) and is not claimed
to contain it. M3g adds losses and does not replace M3c to M3f. No rate for the direction. Only change
at freeze: header words → "frozen".

## M3h

Statements M3h.0–M3h.3 reviewed and approved as written. No new definitions: the
class, loss and iteration are those of M3g. The start condition of M3g is replaced by smoothness on the
whole line, `φ (s + δ) ≤ φ s + φ' s * δ + β / 2 * δ ^ 2` with `0 ≤ β`, written out as a hypothesis, and
the step condition is the product `η * β < 2`. `β = 0` makes the hypotheses inconsistent, so the
statements are vacuous there; harmless. Scope accepted as stated: the exponential loss is not smooth on
the whole line and is not covered; for the logistic loss M3h gives `η < 8` on normalised data, which
M3e already proves and M3f sharpens; the new content is smooth losses in the class other than the
logistic loss, from any start. Order of work, recorded as an exception to the rule at the top of this
file: by the maintainer's decision the proofs and a non-vacuity example with a loss that is not logistic
(`log (1 + exp (s - 1)) + log (1 + exp s)`, from `w₀ = 0`) were written against the draft before the
freeze; the statements were not changed between the draft and the freeze. Only change at freeze: header
words → "frozen".

## M3i

Statements M3i.0–M3i.3 reviewed and approved as written. No new definitions; the setting is that of M3a
and M3c.0 (exponential loss from `0`, `‖z i‖ ≤ 1`, `0 < η ≤ 1`). Every bound is a product, with no
division by `γ`, `‖w t‖` or the logarithm; the logarithm is taken of a number that is at least `1`; the
normalised iterate appears only for `t ≥ 1`. Review points: M3i.0 from the M3a potential and
`-log (n R) ≤ margin`; M3i.1 from M3c.0 and `exp (-‖w‖) ≤ R`; M3i.2 from Lemma A of M3a; M3i.3 from M3i.0,
M3i.1 and homogeneity of the margin. Scope accepted as stated: the margin gap is `O(1 / log t)`; the
direction is only `O(1 / √(log t))` in distance, weaker than the `O(1 / log t)` of Soudry et al. (2018),
Theorem 5, which needs `w t = ŵ log t + ρ t` with `ρ` bounded (not formalised). Only change at freeze:
header words → "frozen".

## M3j

Statements M3j.0–M3j.2 reviewed and approved as written. No new definitions; the setting is that of M3a
and M3i. The extra hypothesis is a dual certificate, written out: weights `α i ≥ 0` with
`u₀ = -∑ i, α i • z i` and `α i * (-⟪u₀, z i⟫ - margin z u₀) = 0`, and a constant `κ > 0` with
`κ * ‖v‖ ≤ ∑ i, α i * |⟪v, z i⟫|` for all `v` orthogonal to `u₀`. Every bound is a product. Review
points: M3j.0 by weak duality (`∑ α > 0` since `u₀ ≠ 0`); M3j.1 from M3i.0, slackness and
`∑ α i ⟪v, z i⟫ = 0`; M3j.2 from M3j.1 and M3i.1. Scope accepted as stated: existence of the certificate
(SVM duality) is not proved; `κ > 0` is a real non-degeneracy condition, different from the paper's
almost-all-datasets condition; only the part of `w t` orthogonal to `u₀` is bounded, not the
description `w t = ŵ log t + ρ t`; exponential loss from `0`. Required with the proofs: a non-vacuity
example on the two-sample data of `M3a/NonVacuity.lean` with an explicit certificate and `κ = 1`.
Only change at freeze: header words → "frozen".

## Proof status

This section records machine checks, not a human review of the proofs.

* Proved: M1.0–M1.5, M3a.0–M3a.3, M3b.0–M3b.2, M3c.0–M3c.6, M3d.0–M3d.3, M3e.0–M3e.3, M3f.0–M3f.2, M3g.0–M3g.5, M3h.0–M3h.3, M3i.0–M3i.3 and M3j.0–M3j.2 (every frozen statement). `src/ImplicitBias/Check.lean` has one
  `example` per statement, so the build fails if a proof stops matching its frozen statement.
* Non-vacuity for the later milestones: `src/ImplicitBias/M3b/NonVacuity.lean` (M3b),
  `src/ImplicitBias/M3d/NonVacuity.lean` (M3c from a nonzero starting point; M3d with `B = 2`),
  `src/ImplicitBias/M3g/NonVacuity.lean` (M3g, for the loss `exp s + log(1 + exp s)`),
  `src/ImplicitBias/M3h/NonVacuity.lean` (M3h, for `log(1 + exp(s - 1)) + log(1 + exp s)` from `w₀ = 0`) and
  `src/ImplicitBias/M3j/NonVacuity.lean` (M3j, an explicit certificate with `κ = 1` on the two-sample data).
* Axiom audit (`src/ImplicitBias/Audit.lean`): every main theorem depends only on `propext`,
  `Classical.choice` and `Quot.sound`. No `sorryAx`.
* Non-vacuity examples: `src/ImplicitBias/M1/NonVacuity.lean` and `src/ImplicitBias/M3a/NonVacuity.lean`.

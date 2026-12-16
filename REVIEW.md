Independent review of lana-agents/curves-jacobian PR #3 at 8337130487031c7d8f142e2c8d61f98e700b9b55

Scope: the full diff `origin/main...pr3` (base c3fe84d, i.e. PR #2 merged). It touches 4 files: `Cusp/GaloisSubcover.lean` (new, 96 lines), `Cusp/BelyiDataBaseChange.lean` (new, 656 lines), `Cusp/BelyiCuspSpecPadic.lean` (+167/−7) and `CurvesJacobian.lean` (2 imports).

## 1. Shells and trust escapes: none found
- The added lines contain no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` or `opaque`.
- `HasGaloisBelyiData` (`Cusp/Cor38Exists.lean`) and `BelyiData` are **not modified** by the PR. The p-adic Galois Belyi data is genuinely constructed:
  - `hasGaloisBelyiData_bcExt` builds a full `BelyiData` structure literal over `M = compField K ι = K·ι(M₀) ⊆ Ω`. Every field is populated by base change: `Q` and `W` via `bcExt`; the opens via `bcπ⁻¹`; the filled points via `ratLift`, together with proofs of uniqueness and rationality (`exists_ratLift`); hyperbolicity via `hyp_bcX`, which uses `curveGenus_bcX_eq` and `cuspDegree_le_bc`; `FQ` and `β` via `exists_bcSpecΓ_hom`; and `FV` via `exists_bcFV`.
  - It then proves `UW_{r-m} = V' ×_{X_K} (U_{X₀})_K` pointwise, from `UW_{r-m} = V ×_X U_{X₀}`.
- **Galois-ness is really preserved.** `exists_bcFV` builds `c : V' ⟶ V ×_X X_K` and shows that `c` is finite étale. It does this by realising `c` as the base change of `Spec M' ⟶ Spec K ×_{K₀} Spec M₀` via the `Q1`/`Q2` pullback squares. It then proves `c` is a monomorphism, using `M' = K[M₀]` (`compField_ringHom_ext` + `eq_of_comp_specMap_eq`).
  - `isGalois_coverObj_of_mono_pullback` (GaloisSubcover) then gives Galois-ness of `coverObj FV'`. Its argument is correct. The fibre map of a mono is injective. The stabiliser of a point is the preimage under `π₁(j)` of a stabiliser in `π₁(X)`, which is normal because `V → X` is Galois. A connected cover whose image is normal is Galois.
  - This argument needs no surjectivity of `π₁(j)`, which matters because `K/K₀` is transcendental. Connectedness of `V'` comes from the integrality of the base-changed curve `D₀.CV.bcExt M`.
- `hasGaloisBelyiData_bcExt_numberField` takes the existing number-field theorem `hasGaloisBelyiData` over `Ω₀ = algebraicClosure K₀ Ω` and transports it with the theorem above. The embedding `K₀ → Ω` factors through `K`, so the `K₀`-structures are compatible.
- No hypothesis stands in for a result. The only inputs are `hDGC`, which is the same global hypothesis as PR #2, and `GaloisBelyiInput`, which the number-field result already used. In the `oncePunctured` versions, `GaloisBelyiInput` is discharged by the existing `nonempty_galoisBelyiInput E hE`, where `hE : E.Ψ₂Sq.Splits` means `E[2]` is `K₀`-rational (IUT I Def 3.1(b)).

## 2. Statements
- `belyiCusp_complete_padic_numberField` and `cor38_exists_padic_numberField` are exactly parts (b) and (d) of `belyiCusp_spec_padic` (approved in PR #2). They are instantiated at `X = (X₀)_K` and `U_X = bcπ⁻¹ U_{X₀}`, with the `HasGaloisBelyiData` premise discharged.
  - The opens range over **all** nonempty `U_{X₀} ≤ X₀.U`, with no residual binders. `preimage_bcπ_le_U` and `preimage_bcπ_nonempty` are genuine lemmas, not hypotheses.
  - This matches [AbsTopII] Cor 3.7 (l.4735–4736: opens defined over a number field). The statements are neither vacuous nor weakened.
- The `oncePunctured` versions specialise to IUT's `X = (E ∖ {O})_K` and have no Belyi-input hypothesis.
- `hasGaloisBelyiData_bcExt` is stated for an arbitrary extension `K/K₀` of characteristic 0, which is more general than the task required.

## 3. Build
- CI (Lean Action CI, `lake build --wfail`) is green at head 8337130 on both the `push` run 49669169943 and the `pull_request` run 49669992612.
- The logs show `Built CurvesJacobian.Cusp.GaloisSubcover`, `...BelyiDataBaseChange` and `...BelyiCuspSpecPadic`, then "Build completed successfully (10416 jobs)", with no `warning:` lines.
- I did not build locally; I relied on CI.

## 4. PR description
The description is accurate. One clarification: the "Validation" section cites run 49669169943. That is the push run on 8337130; the `pull_request` run 49669992612 is also green.

Suggested summary for the description:
- **Proved:**
  - `isGalois_coverObj_of_mono_pullback`: a connected cover that maps monomorphically into the pullback of a Galois cover is Galois, with no surjectivity on `π₁` needed.
  - `hasGaloisBelyiData_bcExt`: Galois Belyi data base-change along any char-0 field extension `K₀ ⊆ K`, over the compositum `K·M₀`.
  - `hasGaloisBelyiData_bcExt_numberField`: opens `(U_{X₀})_K` of curves over a number field with a `GaloisBelyiInput` have Galois Belyi data.
  - Over finite `K/ℚ_p`, with `hDGC` as the only global hypothesis: (b) completeness and (d) Cor 3.8 existence for these opens (`*_padic_numberField`), and for IUT's `(E ∖ {O})_K` with `K₀`-rational `E[2]` with no Belyi-input hypothesis (`*_padic_oncePunctured`).
- **Remaining:**
  - Opens of `X_K` not defined over a number field (not needed by [AbsTopII] Cor 3.7).
  - `hDGC` remains a global hypothesis.
  - The iut pin bump.
- **Validation:** CI `lake build --wfail` is green at 8337130 (runs 49669169943 and 49669992612) with no warnings; no `sorry`, axioms or `native_decide`.

## 5. Conventions and duplication (non-blocking nits)
- Stale docstring: `Cusp/Cor38Exists.lean:240` (docstring of `HasGaloisBelyiData`) still says "TODO(MR9): by base change of the number field Belyi data". It could now point to `hasGaloisBelyiData_bcExt_numberField`. This can be fixed in a follow-up.
- No duplicate declarations found. I grepped the cj sources and `.lake/packages` (belyi, pi1, mathlib, …) for the new names. Mathlib has a `fiber_map_injective_of_mono` in its sites/points API, but in a different namespace and about different objects, so there is no clash.
- `set_option backward.isDefEq.respectTransparency false` is file-wide in `BelyiDataBaseChange.lean`. The same pattern is already used elsewhere in the repo.

VERDICT: APPROVE 8337130487031c7d8f142e2c8d61f98e700b9b55

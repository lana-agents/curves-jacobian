Independent review of lana-agents/curves-jacobian PR #2 at 161c0b47403dd3e0ec00b523a7dd3a94e4e96a24

Scope: the full diff `origin/main...161c0b4` (merge base 6836a62, 10 commits, 62 files, +967/−319). An earlier
65-file count came from a stale `origin/main`. Context: STATUS.md T2 (iut branch `reviews/thm311-status`).

## 1. Shells / trust escapes — none found
- No `sorry`, `admit`, `axiom`, `native_decide`, `opaque`, `implemented_by` or `unsafe` added.
- The only global hypothesis standing in for a literature theorem is the DGC:
  - `RelIsomDGCFin K` (new, `Cusp/DGCFin.lean`): the rel-isom-DGC existence half over all finite extensions of `K`.
  - It is obtained from MR8's NF `hDGC` (`of_numberField`) or from `hDGC : LocAn.ForallMLF p (RelIsomDGC.Exists ·)` over all finite `L/ℚ_p` (`of_padic`). `ForallMLF` really is "every finite extension of ℚ_p".
  - Both derivations are genuine proofs (tower finiteness), not definitional tricks.
- New instance-style arguments `[IsSlimGk M Ω]` and `[CharZero M]` are dischargeable: `isSlimGk_numberField` (instance), `isSlimGk_of_finite`, and `isSlimGk_padic` (already on main).
- Some existing lemmas gain new arguments `(β : M ≃+* M) (hF : F lies over Spec β)`: `map_isoPiHom_mem_arithCusps`, `map_mem_arithCusps(_iff)_of_isConjInduced` and `exists_resAlg_coverRing`. This is the generalisation needed now that `NumberField`'s "everything is algebraic over ℚ" is gone. Every caller discharges `hF` from data it already has (`exists_semilinearAut`, `twistSpecIso_hom_sKU`, `RingEquiv.refl` + `hF` in `FillAutUnique`). These arguments are not trust hypotheses.
- **`HasGaloisBelyiData Ω CX hcX UX`** (new `def`, `Cor38Exists.lean`) is a per-open *premise* of (b) completeness and (d) Cor 3.8 existence in `belyiCusp_spec_of_data` / `belyiCusp_spec_padic`. It is not a global assumption, and it is a genuine existential, not something true by definition:
  - Belyi data `D` over a finite `M'/K`, with `UW_{r-m} = V ×_X U_X` and `D.FV` Galois.
  - Over number fields it is proved (`hasGaloisBelyiData`), so the NF results are unconditional as before.
  - **Over `K/ℚ_p` it has not yet been shown to hold for any open.** So (b) and (d) of `belyiCusp_spec_padic` presently have no proved instance. The PR states this honestly as TODO(MR9) debt (base change of NF Belyi data along `M₀ ⊆ M₀K`), in both the docstrings and the description.
  - I accept it as an honest intermediate interface (it plays the role of the paper's restriction to opens "defined over a number field", l.4735–4736). The manager should not count T2's done-when as met (see §4).

## 2. Statements
- Number-field statements are **not weakened**: `belyiCusp_spec`, `belyiCusp_complete`, `exists_belyiChain_cor38₂`, `cor38_exists`, `belyiCusp_spec_oncePunctured` and `exists_belyiData(_normal)`.
  - They keep the same hypotheses: NF `hDGC`, `GaloisBelyiInput`, and `[NumberField K] [NumberField M]`, which are now explicit binders instead of section variables.
  - They keep the same conclusions, and are now derived from the `_of_data` versions.
- `IsGeomCandidate₂` and `GeomModel` replace `NumberField M'` by `CharZero M'` + `FiniteDimensional K M'`. Over an NF `K` this is equivalent, so soundness (a) is not weakened. Over `ℚ_p` it is the right notion (curve over a finite extension).
- `GaloisBelyiInput` / `StrictlyBelyiInput` drop the `[NumberField M]` parameter. This is harmless: the NF construction theorems still require it.
- `BelyiData` gains a field `finDim : FiniteDimensional K M`, which was automatic before and is supplied by `inferInstance` in the NF construction.
- `belyiCusp_spec_padic` matches [AbsTopII] Cor 3.7 (a), (b), (c) and Cor 3.8 (existence and uniqueness) for `K/ℚ_p` finite, with `X₂` over a finite extension of ℚ_p:
  - (a) soundness, (c) functoriality and (e) Cor 3.8 uniqueness are unconditional.
  - (b) and (d) are conditional on `HasGaloisBelyiData`, as above.
- `cor38_exists_of_data` correctly takes separate `RelIsomDGCFin K₁`, `RelIsomDGCFin K₂`.
- The signatures used by iut at its current pin (`belyiCusp_spec Ω C hc hDGC S`, `GaloisBelyiInput C M`, `IsGeomCandidate₂` restated in `Reconstruction/Cusp/BelyiSpec.lean`) look compatible with a pin bump. This is not verified by a build.

## 3. Build
- Lean Action CI on the head 161c0b4 is **green**:
  - run 49569163855 (push) and run 49569181718 (pull_request), both `lake build --wfail`;
  - log: "Build completed successfully (10414 jobs)";
  - `CurvesJacobian.Cusp.DGCFin` and `CurvesJacobian.Cusp.BelyiCuspSpecPadic` are built (both added to `CurvesJacobian.lean`).
- No local build: CI suffices.
- No `set_option` / `nolint` escapes were added to get CI green. The CI-round commits only add finiteness instances, `omit` lines for unused section variables, and `haveI`s.

## 4. PR description — inaccuracies (the author could not edit it; use the summary below)
- It says `Cusp/ArithmeticPadic.lean` "adds `isSlimGk_padic`". That file and lemma are already on `main`; the PR does not touch them.
- Its "Validation" section is stale. CI is green on 161c0b4.
- T2's done-when ("`GaloisBelyiInput`/`exists_belyiChain_cor38₂` for `[IsSlimGk M Ω]`, quantifying only over NF-defined opens; `belyiCusp_spec` over `K/ℚ_p` from `hDGC`") is only **partly** met:
  - Over ℚ_p, (b) and (d) are proved only for opens with `HasGaloisBelyiData`, and no such open is constructed yet.
  - `exists_belyiChain_cor38₂` itself still needs `[NumberField K] [NumberField M]`.
  - No iut pin bump is part of this PR.
  - The "Remaining debts" section says this correctly.

## 5. Conventions / duplication
- New lemmas follow existing naming: `_tower` and `_semilinear` variants of `exists_arithCusps_*`, `isCuspPlace_comap_coverσ_*`, `coverConst_of_semilinear`.
- `isAlgebraic_apply_of_semilinear` is a near copy of `isAlgebraic_apply_of_eq_on` (same file, `NonRationalFill.lean`). This is minor and acceptable.
- `inv_sKU_semilinear` generalises the existing `twistSpecIso_inv_sKU` pattern. No problematic duplication.

## Suggested PR description (for the manager)
**MR8 → MR9 R8b (wave 2, T2): `belyiCusp` over `[IsSlimGk]` fields and over finite `K/ℚ_p`.**

*Proved:*
- The Belyi-chain machinery of [AbsTopII] Cor 3.7/3.8 (`GeomModel`, `Model*`, `BelyiChain*`, `Candidate*`, `Fill*`, `Cor37b`, `Cor38Exists`, `BelyiCuspSpec`) now works over char-0 fields with slim `G_K` (`[CharZero K] [IsSlimGk K Ω]`) instead of `[NumberField K]`. Finite extensions are explicit `FiniteDimensional` hypotheses.
- The DGC input is `RelIsomDGCFin K` (`Cusp/DGCFin.lean`), obtained from NF `hDGC` (`of_numberField`) or from `hDGC : ∀ L/ℚ_p finite, RelIsomDGC.Exists L` (`of_padic`).
- New: `HasGaloisBelyiData` (proved over number fields: `hasGaloisBelyiData`), and `exists_belyiChain_cor38_of_data`, `cor38_exists_of_data`, `belyiCusp_complete_of_data`, `belyiCusp_spec_of_data`.
- New: `belyiCusp_spec_padic` (`Cusp/BelyiCuspSpecPadic.lean`) over finite `K/ℚ_p`, whose only global hypothesis is the ℚ_p-form of `hDGC`:
  - (a) soundness, (c) functoriality and (e) Cor 3.8 uniqueness are unconditional;
  - (b) completeness and (d) Cor 3.8 existence (`X₂` over a finite extension of ℚ_p) hold for every open `U_X` with `HasGaloisBelyiData`.
- All NF results (`belyiCusp_spec`, `belyiCusp_complete`, `exists_belyiChain_cor38₂`, `cor38_exists`, `belyiCusp_spec_oncePunctured`) keep their statements and are now corollaries.
- No `sorry`, no axioms.

*Remaining debts:*
- (TODO(MR9)) `HasGaloisBelyiData` over `K/ℚ_p` for opens defined over a number field. This needs base change of the NF Belyi data (curves, runs of fillings, filled points, `V⟶X`, `V⟶Q`, `β`) along `M₀ ⊆ M₀K`, and preservation of Galois-ness. Until then, (b) and (d) of `belyiCusp_spec_padic` have no proved instance.
- `exists_belyiChain_cor38₂` / `GaloisBelyiInput`-based results remain NF-only.
- iut pin bump not done.

*Validation:* Lean Action CI (`lake build --wfail`) is green on 161c0b4: runs 49569163855 and 49569181718.

VERDICT: APPROVE 161c0b47403dd3e0ec00b523a7dd3a94e4e96a24

Independent review of lana-agents/curves-jacobian PR #1 at b350f773536f3d58a178f6dcbae579a721d56b55

Scope: all of `git diff origin/main...b350f77` (one commit, 3 files: `Blueprint.md`,
`CurvesJacobian/Kummer/JacobianLocalField.lean`, `CurvesJacobian/LocAn/ThmCMLF.lean`, +60/−20).
Task row: iut `reviews/thm311-status` STATUS.md §4, T1.

## 1. Shells / trust escapes — none
- No `sorry`, `admit`, `axiom`, `native_decide`, `set_option` escapes added.
- No new hypotheses. The PR *removes* the `hKF : JacDivFree X σ hσ L` argument from the two
  Thm C `…_of_ext` theorems (renamed `…_of_padicExt`); `L` is now required to be a finite extension
  of `ℚ_p`, and `JacDivFree` is discharged by the new theorem.
- New `jacDivFree_of_padicExt` (`JacobianLocalField.lean:82`) is a real proof: it embeds `L` into a
  proper normed field (`Padic.exists_localField_of_finiteDimensional`), uses the existing
  `jacDivFree_of_properSpace` and descends with `JacDivFree.of_ext`. Same pattern as `jacDivFree_padic`.
- No allowlist/ROADMAP files touched.

## 2. Statements
- `placeOfF_eq_of_xSectionGk_conj_of_padicExt` / `placeOfF_eq_of_ratSectionGk_conj_of_padicExt`:
  [LocAn] Thm C (profinite, injectivity of the section map on rational points) for `k ⊆ L`,
  `L/ℚ_p` finite, genus ≠ 0. The conclusion and the remaining hypotheses (`hg`, `hHL`, `hx`, `hy`,
  `hδ`) are the same as before; only `hKF` is gone. Not weakened, not vacuous.
- The gap to [LocAn] Def. 15.4(i) (subfields of *finitely generated* extensions of `ℚ_p`) is stated
  honestly in the module doc, a `TODO(MR7)` and Blueprint §MR7.
- T1 acceptance ("no `hKF` argument remains in curves-jacobian's Thm C/MR7 layer"): met. The `_padic`
  and `_numberField` forms already used `jacDivFree_padic`/`jacDivFree_numberField`. Remaining
  `hKF : IsKummerFaithfulJac D` arguments are only in the general-`D` machinery
  (`LocAn/ThmC.lean`, `Kummer/PrincipalEta.lean`, `PrincipalDescent.lean`), which these field-specific
  forms instantiate. That is expected.

## 3. Build
- CI "Lean Action CI" (`lake build --wfail`), run 48956877624, `pull_request` event,
  headSha = b350f773536f3d58a178f6dcbae579a721d56b55: **SUCCESS**, "Build completed successfully
  (10412 jobs)". The log has `✔ Built CurvesJacobian.Kummer.JacobianLocalField` and
  `✔ Built CurvesJacobian.LocAn.ThmCMLF`, with no warnings (warnings fail the build under `--wfail`).
  The push run 48931869421 on the same SHA also succeeded. CI lint/nanoda/axiom-audit steps are
  skipped by the repo's config (same as on main). The repo has no other validation scripts.
- Local: `lake exe cache get` + `LEAN_NUM_THREADS=2 lake build CurvesJacobian.LocAn.ThmCMLF
  CurvesJacobian.Kummer.JacobianLocalField` at b350f77 — see the result line below.
- Changed `.lean` lines are all ≤ 100 characters.

## 4. Downstream
- The old names `placeOfF_eq_of_{x,rat}SectionGk_conj_of_ext` have no other uses in this repo.
  lana-agents/iut `main` doesn't use them either (it pins curves-jacobian at cb06131 = main). Removing
  them breaks nothing.

## 5. Blueprint / PR description
- Blueprint §MR7 edits are accurate. I checked that every named declaration/file exists at b350f77:
  `InnerRigidGalois.lean` (`eq_of_chartHom_conj`), `InnerRigidAffine.lean` (`innerRigid`),
  `isSlimGk_padic`, `UniqueProperNF/MLF.lean`, `UniqueNF.lean` (`relIsomDGC_unique_numberField`,
  `relIsomDGC_unique_padic`), `ExistsAssembly.lean` (`relIsomDGC_exists_mlf`,
  `relIsomDGC_exists_numberField`, debts `ExistsProperMLF`, `AffineReduction`, `DescentNF`). The three
  debts are listed as open, matching the ExistsAssembly module doc.
- The PR description is short (commit title + provenance note) but accurate. It doesn't repeat the
  remaining gap (finitely generated extensions of `ℚ_p`). That gap is recorded in code and
  Blueprint. Non-blocking.

## Non-blocking suggestions
a. Removing the general `…_of_ext` forms (hypothesis `JacDivFree` over an arbitrary `L ⊇ k`) loses a
   strictly more general API. That form is what the `TODO(MR7)` (finitely generated extensions of
   `ℚ_p`) would plug into. You could keep it under a name like `…_of_jacDivFree_ext` next to the
   `_of_padicExt` corollaries. This is consistent with T1's wording ("no hKF argument remains"), so
   it doesn't block.
b. `jacDivFree_padic` is now the special case `L = k` of `jacDivFree_of_padicExt` and could be
   proved from it in one line. This is minor duplication.

## Conclusion
Small, honest, correct change that does T1. No trust escapes, statements are faithful, and CI is
green on the exact head SHA.

VERDICT: APPROVE b350f773536f3d58a178f6dcbae579a721d56b55

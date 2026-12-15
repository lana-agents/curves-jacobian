/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import CurvesJacobian.Cusp.BelyiCuspSpec
import CurvesJacobian.Cusp.ArithmeticPadic

/-!
# The Belyi cuspidalisation `belyiCusp` over finite extensions of `ℚ_p` (MR8 → MR9 R8b)

[AbsTopII] Cor 3.7 (`Topics in Absolute Anabelian Geometry II.txt` l.4698–4777) is stated for a
field `k` of characteristic zero with slim `G_k`, a cyclotomic character with open image for
some `l`, and the rel-isom-DGC ([AbsTopI] Ex 4.8 (i): hyperbolic orbicurves over generalised
sub-`p`-adic fields); its conclusions concern the opens `U_X ⊆ X` *defined over a number field*
(l.4735–4736). Here `K` is a finite extension of `ℚ_p` (`G_K` slim, `isSlimGk_padic`), and the
only DGC input is `hDGC : ∀ L/ℚ_p finite, RelIsomDGC.Exists L` (`CurvesJacobian.LocAn.ForallMLF`,
the hypothesis form of `CurvesJacobian.LocAn.relIsomDGC_exists_mlf`; the same literature theorem
as MR8's `hDGC` over number fields, [LocAn] Thm A / [Mzk5] Thm 4.12).

**Main theorem** (`CurvesJacobian.Cusp.belyiCusp_spec_padic`): the specialisation of
`CurvesJacobian.Cusp.belyiCusp_spec_of_data` to `K/ℚ_p` finite:
(a) soundness and (c) functoriality of `belyiCusp (Π_X)` and (e) uniqueness in Cor 3.8 hold
unconditionally; (b) completeness and (d) Cor 3.8 existence (for `X₂` over a finite extension of
`ℚ_p`) hold for every nonempty open `U_X` admitting Galois Belyi data
(`CurvesJacobian.Cusp.HasGaloisBelyiData`).

**Remaining debt** (TODO(MR9)): `HasGaloisBelyiData` for the opens `U_X` defined over a number
field, when `X` and its Galois Belyi input are the base change of number field data (IUT's
`X_v`, `C_v`). Over a number field this is `CurvesJacobian.Cusp.hasGaloisBelyiData` (Belyi's
theorem, `Belyi.Anabelian.exists_belyi_open_le`); over `K/ℚ_p` it needs the base change of the
number field Belyi data `BelyiData` (curves, runs of fillings, rational filled points, the
finite étale maps `V ⟶ X`, `V ⟶ Q`, `β`) along `M₀ ⊆ M₀K` and the Galois property of the base
changed `V ⟶ X`.
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale Belyi Belyi.Anabelian
  PreGaloisCategory

universe u

noncomputable section

namespace CurvesJacobian.Cusp

variable (p : ℕ) [Fact p.Prime] {K : Type u} [Field K] [Algebra ℚ_[p] K]
  [FiniteDimensional ℚ_[p] K] [CharZero K] (Ω : Type u) [Field Ω] [Algebra K Ω] [IsSlimGk K Ω]
  [IsAlgClosed Ω] [Algebra.IsAlgebraic K Ω] [CharZero Ω] (CX : HypCurve K)
  (hcX : (CX.U : Set CX.Xbar)ᶜ.Nonempty)

attribute [local instance] isAlgClosure_of_isAlgebraic

/-- **`belyiCusp` of `Π_X` over a finite extension `K` of `ℚ_p`** ([AbsTopII] Cor 3.7 (a), (b),
Cor 3.8; the instances `CharZero K`, `IsSlimGk K Ω` are `charZero_padic`, `isSlimGk_padic`),
assuming the rel-isom-DGC over all finite extensions of `ℚ_p` (`hDGC`):
(a) every candidate in `belyiCusp (Π_X)` is geometric, `Π_Y ↠ Π_{Y'} ↪ Π_X` for a curve `Y` over
a finite extension of `K`;
(b) for every nonempty open `U_X ⊆ X` admitting Galois Belyi data some candidate recovers
`Π_V ×_{Π_X} Π_{U_X} ↠ Π_V`;
(c) `belyiCusp` is functorial in isomorphisms `Π_X ≅ E'` of cuspidal extensions;
(d) for such `U_X`, every isomorphism `Φ : Π_X ≅ Π_{X₂}` to an affine hyperbolic curve over a
finite extension of `ℚ_p` lifts to `φ_U : Π_{U_X} ≅ Π_{U_{X₂}}` (Cor 3.8, existence);
(e) such lifts are unique up to inner automorphisms from `ker(Π_{U_X} ↠ Π_X)` (Cor 3.8,
uniqueness). -/
theorem belyiCusp_spec_padic (hDGC : LocAn.ForallMLF.{u} p fun L _ _ ↦ RelIsomDGC.Exists L) :
    (∀ x ∈ belyiCusp (arithmeticExt Ω CX hcX), IsGeomCandidate₂ Ω CX hcX x) ∧
    (∀ (UX : CX.Xbar.Opens) (hUX : UX ≤ CX.U) (hne : (UX : Set CX.Xbar).Nonempty),
      HasGaloisBelyiData Ω CX hcX UX → ∀ (α₀ : fiber (basePoint Ω CX hcX) ≅
        fiber (fillPoint Ω (subCurve CX UX hUX hne) (compl_nonempty_of_le hUX hcX) hUX)),
      ∃ x ∈ belyiCusp (arithmeticExt Ω CX hcX),
        x.emb.toMonoidHom.range.Normal ∧
        (∀ (B : x.PiV ≃ₜ* x.PiV) (g : (arithmeticExt Ω CX hcX).Pi),
          (∀ v, x.emb (B v) = g * x.emb v * g⁻¹) →
            ∃ ψ : x.PiU ≃ₜ* x.PiU, ∀ u, x.surj (ψ u) = B (x.surj u)) ∧
        ∃ (k : (arithmeticExt Ω CX hcX).Pi)
          (J : x.PiU ≃ₜ* x.emb.toMonoidHom.range.comap (cor38Fill Ω CX hcX UX hUX hne α₀)),
          ∀ u, cor38Fill Ω CX hcX UX hUX hne α₀ (J u) = k * x.emb (x.surj u) * k⁻¹) ∧
    (∀ {E' : CuspidalExt.{u + 1}} (Φ : (arithmeticExt Ω CX hcX).Iso E'),
      ∀ x ∈ belyiCusp (arithmeticExt Ω CX hcX), x.transport Φ ∈ belyiCusp E') ∧
    (∀ {K₂ : Type u} [Field K₂] [Algebra ℚ_[p] K₂] [FiniteDimensional ℚ_[p] K₂] [CharZero K₂]
      (Ω₂ : Type u) [Field Ω₂] [Algebra K₂ Ω₂] [IsSlimGk K₂ Ω₂] [IsAlgClosed Ω₂]
      [Algebra.IsAlgebraic K₂ Ω₂] [CharZero Ω₂] (CX₂ : HypCurve K₂)
      (hcX₂ : (CX₂.U : Set CX₂.Xbar)ᶜ.Nonempty)
      (Φ : (arithmeticExt Ω CX hcX).Iso (arithmeticExt Ω₂ CX₂ hcX₂))
      (UX : CX.Xbar.Opens) (hUX : UX ≤ CX.U) (hne : (UX : Set CX.Xbar).Nonempty),
      HasGaloisBelyiData Ω CX hcX UX → ∀ (α₀ : fiber (basePoint Ω CX hcX) ≅
        fiber (fillPoint Ω (subCurve CX UX hUX hne) (compl_nonempty_of_le hUX hcX) hUX)),
      ∃ (UX₂ : CX₂.Xbar.Opens) (hUX₂ : UX₂ ≤ CX₂.U) (hne₂ : (UX₂ : Set CX₂.Xbar).Nonempty),
        ∀ α₂ : fiber (basePoint Ω₂ CX₂ hcX₂) ≅
            fiber (fillPoint Ω₂ (subCurve CX₂ UX₂ hUX₂ hne₂) (compl_nonempty_of_le hUX₂ hcX₂)
              hUX₂),
          ∃ φU : (arithmeticExt Ω (subCurve CX UX hUX hne) (compl_nonempty_of_le hUX hcX)).Pi ≃ₜ*
              (arithmeticExt Ω₂ (subCurve CX₂ UX₂ hUX₂ hne₂) (compl_nonempty_of_le hUX₂ hcX₂)).Pi,
            ∀ e, cor38Fill Ω₂ CX₂ hcX₂ UX₂ hUX₂ hne₂ α₂ (φU e) =
              Φ.pi (cor38Fill Ω CX hcX UX hUX hne α₀ e)) ∧
    (∀ (UX : CX.Xbar.Opens) (hUX : UX ≤ CX.U) (hne : (UX : Set CX.Xbar).Nonempty)
      (α₀ : fiber (basePoint Ω CX hcX) ≅
        fiber (fillPoint Ω (subCurve CX UX hUX hne) (compl_nonempty_of_le hUX hcX) hUX))
      {P : Type u} [Group P] [TopologicalSpace P]
      (φ₁ φ₂ : P ≃ₜ* (arithmeticExt Ω (subCurve CX UX hUX hne) (compl_nonempty_of_le hUX hcX)).Pi),
      (∀ p, cor38Fill Ω CX hcX UX hUX hne α₀ (φ₂ p) = cor38Fill Ω CX hcX UX hUX hne α₀ (φ₁ p)) →
      ∃ n ∈ (cor38Fill Ω CX hcX UX hUX hne α₀).ker, ∀ p, φ₂ p = n * φ₁ p * n⁻¹) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ :=
    belyiCusp_spec_of_data Ω CX hcX (RelIsomDGCFin.of_padic p hDGC)
  refine ⟨h1, h2, h3, ?_, h5⟩
  intro K₂ _ _ _ _ Ω₂ _ _ _ _ _ _ CX₂ hcX₂ Φ UX hUX hne hB α₀
  exact h4 Ω₂ (RelIsomDGCFin.of_padic p hDGC) CX₂ hcX₂ Φ UX hUX hne hB α₀

end CurvesJacobian.Cusp

/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import CurvesJacobian.Cusp.Cor38Exists
import CurvesJacobian.Cusp.BelyiDataExists
import CurvesJacobian.Cusp.RationalFibre
import CurvesJacobian.Cusp.GaloisSubcover
import CurvesJacobian.Cusp.GaloisFibreTransitive
import CurvesJacobian.LocAn.HypCurveBcExt

/-!
# Base change of Galois Belyi data along a field extension (MR9, T2c)

[AbsTopII] Cor 3.7 (`Topics in Absolute Anabelian Geometry II.txt` l.4698–4777) concerns the opens
`U_X ⊆ X` *defined over a number field* (l.4735–4736). Here `X = (X₀)_K` is the base change
(`Belyi.Anabelian.HypCurve.bcExt`) of an affine hyperbolic curve `X₀` over a field `K₀` to an
arbitrary extension field `K` (e.g. a number field into a finite extension of `ℚ_p`; `K/K₀` is
not algebraic), and `U_X = (U_{X₀})_K`.

**Main theorem** (`CurvesJacobian.Cusp.hasGaloisBelyiData_bcExt`): Galois Belyi data of `U_{X₀}`
(`HasGaloisBelyiData`, over a finite extension `M₀/K₀`) base-change to Galois Belyi data of
`U_X`, over the compositum `M' = K·M₀` inside `Ω` (`compField`, finite over `K`). All the data
of `BelyiData` are base-changed along `M₀ ⊆ M'`: the curves `Q`, `W` (`HypCurve.bcExt`), the
runs of fillings (preimages), the filled points (the unique points over the `M₀`-rational
points, `exists_ratLift`), `V ⟶ Q` and `β` (`exists_bcSpecΓ_hom`), and `V ⟶ X`
(`exists_bcFV`: `V' = V ×_{M₀} M' ⟶ X ×_{K₀} K`, which is finite étale since it factors as the
base change of `Spec M' ⟶ Spec K ×_{K₀} Spec M₀` followed by the base change of `V ⟶ X`).

**Galois property.** `V' ⟶ X_K` factors through a monomorphism `V' ↪ V ×_X X_K` (since
`M' = K[M₀]`, `compField_ringHom_ext`), so it is Galois when `V ⟶ X` is
(`isGalois_coverObj_of_mono_pullback`). No normality of `M'/K` is needed.

**Number fields** (`CurvesJacobian.Cusp.hasGaloisBelyiData_bcExt_numberField`): for `K₀` a
number field and a Galois Belyi input `S` of `X₀` (over a number field), every nonempty open
`U_{X₀} ⊆ X₀` gives Galois Belyi data of `(U_{X₀})_K` over any field `K ⊇ K₀` of
characteristic `0` (from the number field case `hasGaloisBelyiData`, applied over the algebraic
closure of `K₀` in `Ω`).
-/

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale Belyi
  Belyi.Anabelian PreGaloisCategory

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace CurvesJacobian.Cusp

/-! ### Rational points under base change -/

section RatPt

/-- `Spec M ⟶ Spec M` at its point: `(Spec M).fromSpecResidueField c` is an isomorphism. -/
lemma isIso_fromSpecResidueField_spec (M : Type u) [Field M] (c : Spec (.of M)) :
    IsIso ((Spec (.of M)).fromSpecResidueField c) := by
  have hp := (Scheme.SpecToEquivOfField M (Spec (.of M))).symm_apply_apply (𝟙 _)
  generalize Scheme.SpecToEquivOfField M (Spec (.of M)) (𝟙 _) = p at hp
  obtain ⟨d, ρ'⟩ := p
  obtain rfl : d = c := Subsingleton.elim _ _
  change Spec.map ρ' ≫ (Spec (.of M)).fromSpecResidueField d = 𝟙 _ at hp
  obtain ⟨g, hg⟩ : ∃ g, Spec.map g = (Spec (.of M)).fromSpecResidueField d :=
    ⟨Spec.preimage _, Spec.map_preimage _⟩
  rw [← hg] at hp ⊢
  have h1 : g ≫ ρ' = 𝟙 _ := Spec.map_injective (by rw [Spec.map_comp, hp, Spec.map_id])
  have hinj : Function.Injective ρ'.hom := ρ'.hom.injective
  have h2 : ρ' ≫ g = 𝟙 _ := by
    ext a
    apply hinj
    change ρ'.hom (g.hom (ρ'.hom a)) = ρ'.hom a
    have := congrArg (fun φ : CommRingCat.of M ⟶ CommRingCat.of M ↦ φ.hom (ρ'.hom a)) h1
    exact this
  haveI : IsIso g := ⟨⟨ρ', h1, h2⟩⟩
  infer_instance

/-- An `M`-rational point `x` of an `M`-scheme is the image of a section of the structure
morphism. -/
lemma exists_section_of_isIso_residueFieldMap {M : Type u} [Field M] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of M)) (x : X) [IsIso (f.residueFieldMap x)] :
    ∃ s : Spec (.of M) ⟶ X, s ≫ f = 𝟙 _ ∧ ∀ a, s a = x := by
  haveI := isIso_fromSpecResidueField_spec M (f x)
  have e : X.fromSpecResidueField x ≫ f =
      Spec.map (f.residueFieldMap x) ≫ (Spec (.of M)).fromSpecResidueField (f x) :=
    (f.SpecMap_residueFieldMap_fromSpecResidueField x).symm
  haveI : IsIso (X.fromSpecResidueField x ≫ f) := by rw [e]; infer_instance
  refine ⟨inv (X.fromSpecResidueField x ≫ f) ≫ X.fromSpecResidueField x, ?_, fun a ↦ ?_⟩
  · rw [Category.assoc, IsIso.inv_hom_id]
  · rw [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]

variable (M M' : Type u) [Field M] [Field M'] [Algebra M M'] {X : Scheme.{u}}
  [X.Over (Spec (.of M))]

/-- **The point over a rational point.** Over an `M`-rational point `x` of `X` lies exactly one
point of `X_{M'} = Spec M' ×_M X`, and it is `M'`-rational. -/
theorem exists_ratLift (x : X) [IsIso ((X ↘ Spec (.of M)).residueFieldMap x)] :
    ∃ y : bcX M M' X, bcπ M M' X y = x ∧ (∀ y', bcπ M M' X y' = x → y' = y) ∧
      IsIso ((bcX M M' X ↘ Spec (.of M')).residueFieldMap y) := by
  obtain ⟨s, hs, hsx⟩ := exists_section_of_isIso_residueFieldMap (X ↘ Spec (.of M)) x
  let s' : Spec (.of M') ⟶ bcX M M' X :=
    pullback.lift (𝟙 _) (specAlgebraMap M M' ≫ s) (by
      rw [Category.id_comp, Category.assoc, hs, Category.comp_id])
  have hs' : s' ≫ (bcX M M' X ↘ Spec (.of M')) = 𝟙 _ := pullback.lift_fst _ _ _
  obtain ⟨a⟩ : Nonempty (Spec (.of M')) := inferInstance
  refine ⟨s' a, ?_, fun y' hy' ↦ ?_, isIso_residueFieldMap_of_comp_eq_id s' _ hs' a⟩
  · change (s' ≫ bcπ M M' X) a = x
    rw [pullback.lift_snd, Scheme.Hom.comp_apply, hsx]
  · let e := pullbackSymmetry (specAlgebraMap M M') (X ↘ Spec (.of M))
    have h1 : ∀ z : bcX M M' X,
        pullback.fst (X ↘ Spec (.of M)) (specAlgebraMap M M') (e.hom z) = bcπ M M' X z :=
      fun z ↦ by rw [← Scheme.Hom.comp_apply, pullbackSymmetry_hom_comp_fst]
    have hx : bcπ M M' X (s' a) = x := by
      change (s' ≫ bcπ M M' X) a = x
      rw [pullback.lift_snd, Scheme.Hom.comp_apply, hsx]
    have := Scheme.Pullback.subsingleton_fst_fiber (f := X ↘ Spec (.of M))
      (g := specAlgebraMap M M') x (show _ = x from (h1 y').trans hy')
      (show _ = x from (h1 (s' a)).trans hx)
    have h2 := congrArg e.inv this
    rwa [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, e.hom_inv_id] at h2

/-- The unique point of `X_{M'}` over an `M`-rational point `x` of `X`. -/
def ratLift (x : X) [IsIso ((X ↘ Spec (.of M)).residueFieldMap x)] : bcX M M' X :=
  (exists_ratLift M M' x).choose

lemma bcπ_ratLift (x : X) [IsIso ((X ↘ Spec (.of M)).residueFieldMap x)] :
    bcπ M M' X (ratLift M M' x) = x :=
  (exists_ratLift M M' x).choose_spec.1

lemma eq_ratLift (x : X) [IsIso ((X ↘ Spec (.of M)).residueFieldMap x)] {y : bcX M M' X}
    (hy : bcπ M M' X y = x) : y = ratLift M M' x :=
  (exists_ratLift M M' x).choose_spec.2.1 y hy

lemma isIso_residueFieldMap_ratLift (x : X) [IsIso ((X ↘ Spec (.of M)).residueFieldMap x)] :
    IsIso ((bcX M M' X ↘ Spec (.of M')).residueFieldMap (ratLift M M' x)) :=
  (exists_ratLift M M' x).choose_spec.2.2

end RatPt

/-! ### Opens under base change -/

section Opens

variable (M M' : Type u) [Field M] [CharZero M] [Field M'] [Algebra M M']

omit [CharZero M] in
lemma compl_nonempty_preimage_bcπ (X : Scheme.{u}) [X.Over (Spec (.of M))] {U : X.Opens}
    (hU : (U : Set X)ᶜ.Nonempty) :
    ((bcπ M M' X ⁻¹ᵁ U : (bcX M M' X).Opens) : Set (bcX M M' X))ᶜ.Nonempty := by
  obtain ⟨c, hc⟩ := hU
  obtain ⟨y, rfl⟩ := surjective_bcπ M M' X c
  exact ⟨y, hc⟩

/-- Hyperbolicity is preserved by base change. -/
lemma hyp_bcX (X : Scheme.{u}) [X.Over (Spec (.of M))] [IsCurveOver M X] (U : X.Opens)
    (hU : (U : Set X).Nonempty)
    (h : haveI := IsCurveOver.isIntegral M X
      2 < 2 * Anabelian.curveGenus M X + Anabelian.cuspDegree M X U) :
    haveI := IsCurveOver.isIntegral M' (bcX M M' X)
    2 < 2 * Anabelian.curveGenus M' (bcX M M' X) +
      Anabelian.cuspDegree M' (bcX M M' X) (bcπ M M' X ⁻¹ᵁ U) := by
  haveI := IsCurveOver.isIntegral M X
  refine Nat.lt_of_lt_of_le h (Nat.add_le_add ?_ (cuspDegree_le_bc M M' X U hU))
  rw [curveGenus_bcX_eq M M' X]

end Opens

/-! ### The compositum `K·M₀` -/

section CompField

variable {K₀ : Type u} [Field K₀] {K : Type u} [Field K] [Algebra K₀ K] {Ω : Type u} [Field Ω]
  [Algebra K Ω] [Algebra K₀ Ω] [IsScalarTower K₀ K Ω] {M₀ : Type u} [Field M₀]
  [Algebra K₀ M₀] (ι : M₀ →ₐ[K₀] Ω)

variable (K) in
/-- The compositum `K·ι(M₀)` inside `Ω`, as an intermediate field of `Ω / K`. -/
def compField : IntermediateField K Ω :=
  IntermediateField.adjoin K (ι.fieldRange : Set Ω)

omit [Algebra K₀ K] [IsScalarTower K₀ K Ω] in
lemma mem_compField (m : M₀) : ι m ∈ compField K ι :=
  IntermediateField.subset_adjoin K _ ⟨m, rfl⟩

instance finiteDimensional_compField [FiniteDimensional K₀ M₀] :
    FiniteDimensional K (compField K ι) := by
  haveI : FiniteDimensional K₀ ι.fieldRange :=
    (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional
  have h := IntermediateField.adjoin_rank_le_of_isAlgebraic_right K ι.fieldRange
  exact Module.rank_lt_aleph0_iff.mp (h.trans_lt (Module.rank_lt_aleph0_iff.mpr inferInstance))

variable (K) in
/-- `M₀ → K·ι(M₀)`. -/
def compFieldHom : M₀ →+* compField K ι :=
  ι.toRingHom.codRestrict (compField K ι) (mem_compField ι)

omit [Algebra K₀ K] [IsScalarTower K₀ K Ω] in
variable (K) in
@[simp] lemma coe_compFieldHom (m : M₀) : (compFieldHom K ι m : Ω) = ι m := rfl

variable (K) in
/-- The `M₀`-algebra structure of `K·ι(M₀)`. -/
abbrev compFieldAlgebra : Algebra M₀ (compField K ι) := (compFieldHom K ι).toAlgebra

variable (K) in
lemma isScalarTower_compField :
    letI := compFieldAlgebra K ι
    IsScalarTower K₀ M₀ (compField K ι) := by
  letI := compFieldAlgebra K ι
  refine IsScalarTower.of_algebraMap_eq fun c ↦ Subtype.ext ?_
  change algebraMap K₀ Ω c = ι (algebraMap K₀ M₀ c)
  rw [ι.commutes]

/-- **`K·ι(M₀) = K[ι(M₀)]`**: ring homomorphisms out of the compositum are determined by their
restrictions to `K` and to `M₀`. -/
lemma compField_ringHom_ext [FiniteDimensional K₀ M₀] {S : Type*} [CommRing S]
    {v w : compField K ι →+* S} (hK : ∀ k : K, v (algebraMap K _ k) = w (algebraMap K _ k))
    (hM : ∀ m : M₀, v (compFieldHom K ι m) = w (compFieldHom K ι m)) : v = w := by
  haveI : FiniteDimensional K₀ ι.fieldRange :=
    (AlgEquiv.ofInjectiveField ι).toLinearEquiv.finiteDimensional
  have hsub : (compField K ι).toSubalgebra =
      Algebra.adjoin K (ι.fieldRange.toSubalgebra : Set Ω) :=
    ι.fieldRange.adjoin_intermediateField_toSubalgebra_of_isAlgebraic K
      (Or.inr inferInstance)
  have hle : Algebra.adjoin K (ι.fieldRange.toSubalgebra : Set Ω) ≤
      (compField K ι).toSubalgebra := hsub.ge
  suffices h : ∀ y (hy : y ∈ Algebra.adjoin K (ι.fieldRange.toSubalgebra : Set Ω)),
      v ⟨y, hle hy⟩ = w ⟨y, hle hy⟩ by
    ext ⟨y, hy⟩
    exact h y (hsub ▸ hy)
  intro y hy
  induction hy using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨m, rfl⟩ := hy
    exact hM m
  | algebraMap k => exact hK k
  | add y z hy hz ihy ihz =>
    have e : (⟨y + z, hle (add_mem hy hz)⟩ : compField K ι) = ⟨y, hle hy⟩ + ⟨z, hle hz⟩ := rfl
    rw [e, map_add, map_add, ihy, ihz]
  | mul y z hy hz ihy ihz =>
    have e : (⟨y * z, hle (mul_mem hy hz)⟩ : compField K ι) = ⟨y, hle hy⟩ * ⟨z, hle hz⟩ := rfl
    rw [e, map_mul, map_mul, ihy, ihz]

end CompField

/-! ### Morphisms into `Spec` of a ring generated by two subrings -/

/-- Morphisms into `Spec R` agree if they agree after composing with `Spec R ⟶ Spec A` and
`Spec R ⟶ Spec B`, when ring maps out of `R` are determined on `A` and `B`. -/
lemma eq_of_comp_specMap_eq {R A B : CommRingCat.{u}} (f : A ⟶ R) (g : B ⟶ R)
    (hgen : ∀ (S : CommRingCat.{u}) (v w : R ⟶ S), f ≫ v = f ≫ w → g ≫ v = g ≫ w → v = w)
    {Z : Scheme.{u}} {a b : Z ⟶ Spec R} (h₁ : a ≫ Spec.map f = b ≫ Spec.map f)
    (h₂ : a ≫ Spec.map g = b ≫ Spec.map g) : a = b := by
  have key : ∀ {C : CommRingCat.{u}} (h : C ⟶ R), a ≫ Spec.map h = b ≫ Spec.map h →
      h ≫ (Scheme.ΓSpecIso R).inv ≫ a.appTop = h ≫ (Scheme.ΓSpecIso R).inv ≫ b.appTop := by
    intro C h e
    have e' := congrArg Scheme.Hom.appTop e
    simp only [Scheme.Hom.comp_appTop] at e'
    have hn := Scheme.ΓSpecIso_naturality h
    have : h ≫ (Scheme.ΓSpecIso R).inv =
        (Scheme.ΓSpecIso C).inv ≫ (Spec.map h).appTop := by
      rw [Iso.eq_inv_comp, ← Category.assoc, ← hn, Category.assoc, Iso.hom_inv_id,
        Category.comp_id]
    rw [← Category.assoc, this, Category.assoc, e', ← Category.assoc, ← this, Category.assoc]
  apply ext_of_isAffine
  have hvw := hgen _ _ _ (key f h₁) (key g h₂)
  have := congrArg ((Scheme.ΓSpecIso R).hom ≫ ·) hvw
  simpa only [Iso.hom_inv_id_assoc] using this

/-! ### Base change of finite étale maps of affine opens over the same field -/

section SameField

variable (M M' : Type u) [Field M] [Field M'] [Algebra M M']

/-- **Base change of a finite étale `M`-morphism of affine opens** to `M'`: for affine opens
`U₁ ⊆ X₁`, `U₂ ⊆ X₂` of `M`-schemes and a finite étale `f : Spec Γ(U₁) ⟶ Spec Γ(U₂)` over
`Spec M`, the base change `Spec Γ((U₁)_{M'}) ⟶ Spec Γ((U₂)_{M'})` is finite étale over
`Spec M'`. -/
theorem exists_bcSpecΓ_hom {X₁ X₂ : Scheme.{u}} [X₁.Over (Spec (.of M))]
    [X₂.Over (Spec (.of M))] {U₁ : X₁.Opens} {U₂ : X₂.Opens} (hU₁ : IsAffineOpen U₁)
    (hU₂ : IsAffineOpen U₂) (f : Spec Γ(X₁, U₁) ⟶ Spec Γ(X₂, U₂)) [IsFiniteEtale f]
    (hf : f ≫ Spec.map (CommRingCat.ofHom (algebraMap M Γ(X₂, U₂))) =
      Spec.map (CommRingCat.ofHom (algebraMap M Γ(X₁, U₁)))) :
    ∃ f' : Spec Γ(bcX M M' X₁, bcπ M M' X₁ ⁻¹ᵁ U₁) ⟶ Spec Γ(bcX M M' X₂, bcπ M M' X₂ ⁻¹ᵁ U₂),
      IsFiniteEtale f' ∧
      f' ≫ Spec.map (CommRingCat.ofHom (algebraMap M' Γ(bcX M M' X₂, bcπ M M' X₂ ⁻¹ᵁ U₂))) =
        Spec.map (CommRingCat.ofHom (algebraMap M' Γ(bcX M M' X₁, bcπ M M' X₁ ⁻¹ᵁ U₁))) := by
  have hsq₁ := isPullback_specΓ (bcπ M M' X₁) (isPullback_bcπ M M' X₁) rfl hU₁
  have hsq₂ := isPullback_specΓ (bcπ M M' X₂) (isPullback_bcπ M M' X₂) rfl hU₂
  set a₁ := Spec.map ((bcπ M M' X₁).appLE U₁ (bcπ M M' X₁ ⁻¹ᵁ U₁) le_rfl)
  have hw : (a₁ ≫ f) ≫ Spec.map (CommRingCat.ofHom (algebraMap M Γ(X₂, U₂))) =
      Spec.map (CommRingCat.ofHom (algebraMap M' Γ(bcX M M' X₁, bcπ M M' X₁ ⁻¹ᵁ U₁))) ≫
        specAlgebraMap M M' := by
    rw [Category.assoc, hf]; exact hsq₁.w
  refine ⟨hsq₂.lift (a₁ ≫ f) _ hw, ?_, hsq₂.lift_snd _ _ hw⟩
  have htop : IsPullback a₁ (hsq₂.lift (a₁ ≫ f) _ hw) f
      (Spec.map ((bcπ M M' X₂).appLE U₂ (bcπ M M' X₂ ⁻¹ᵁ U₂) le_rfl)) := by
    refine IsPullback.of_bot ?_ (hsq₂.lift_fst _ _ hw).symm hsq₂
    convert hsq₁ using 1
    exact hsq₂.lift_snd _ _ hw
  exact MorphismProperty.of_isPullback (P := @IsFiniteEtale) htop inferInstance

end SameField

/-! ### Base change of `V ⟶ X` along `K₀ ⊆ K`, `M₀ ⊆ M'` -/

section CrossField

variable {K₀ K M₀ M' : Type u} [Field K₀] [Field K] [Field M₀] [Field M'] [CharZero K₀]
  [CharZero K] [Algebra K₀ K] [Algebra K₀ M₀] [Algebra M₀ M'] [Algebra K M'] [Algebra K₀ M']
  [IsScalarTower K₀ M₀ M'] [IsScalarTower K₀ K M'] [FiniteDimensional K M']
  [FiniteDimensional K₀ M₀]

/-- **Base change of a finite étale cover `V ⟶ X` over `Spec M₀ ⟶ Spec K₀`** to
`V' = V ×_{M₀} M' ⟶ X_K = X ×_{K₀} K`, for fields `K₀ ⊆ K`, `M₀ ⊆ M'`, `K ⊆ M'` with `M'/K`
finite and `M' = K[M₀]` (`hgen`): finite étale over `Spec M' ⟶ Spec K`, compatible with the
projections, and Galois if `V ⟶ X` is (via the monomorphism `V' ↪ V ×_X X_K`). -/
theorem exists_bcFV (hgen : ∀ (S : CommRingCat.{u}) (v w : CommRingCat.of M' ⟶ S),
      CommRingCat.ofHom (algebraMap K M') ≫ v = CommRingCat.ofHom (algebraMap K M') ≫ w →
      CommRingCat.ofHom (algebraMap M₀ M') ≫ v = CommRingCat.ofHom (algebraMap M₀ M') ≫ w →
      v = w)
    (CX₀ : HypCurve K₀) (hcX₀ : (CX₀.U : Set CX₀.Xbar)ᶜ.Nonempty) {Xv : Scheme.{u}}
    [Xv.Over (Spec (.of M₀))] {Uv : Xv.Opens} (hUv : IsAffineOpen Uv)
    (FV : Spec Γ(Xv, Uv) ⟶ Spec Γ(CX₀.Xbar, CX₀.U)) [IsFiniteEtale FV]
    (hFV : FV ≫ Spec.map (CommRingCat.ofHom (algebraMap K₀ Γ(CX₀.Xbar, CX₀.U))) =
      Spec.map (CommRingCat.ofHom (algebraMap M₀ Γ(Xv, Uv))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K₀ M₀)))
    (hconn : ConnectedSpace (Spec Γ(bcX M₀ M' Xv, bcπ M₀ M' Xv ⁻¹ᵁ Uv)))
    (hgal : haveI := isIntegral_specSections CX₀ hcX₀; IsGalois (coverObj FV)) :
    ∃ FV' : Spec Γ(bcX M₀ M' Xv, bcπ M₀ M' Xv ⁻¹ᵁ Uv) ⟶ Spec Γ(bcX K₀ K CX₀.Xbar,
        bcπ K₀ K CX₀.Xbar ⁻¹ᵁ CX₀.U),
      ∃ _ : IsFiniteEtale FV',
      FV' ≫ Spec.map (CommRingCat.ofHom
          (algebraMap K Γ(bcX K₀ K CX₀.Xbar, bcπ K₀ K CX₀.Xbar ⁻¹ᵁ CX₀.U))) =
        Spec.map (CommRingCat.ofHom (algebraMap M' Γ(bcX M₀ M' Xv, bcπ M₀ M' Xv ⁻¹ᵁ Uv))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K M')) ∧
      FV' ≫ Spec.map ((bcπ K₀ K CX₀.Xbar).appLE CX₀.U (bcπ K₀ K CX₀.Xbar ⁻¹ᵁ CX₀.U) le_rfl) =
        Spec.map ((bcπ M₀ M' Xv).appLE Uv (bcπ M₀ M' Xv ⁻¹ᵁ Uv) le_rfl) ≫ FV ∧
      (haveI : IsIntegral (Spec Γ(bcX K₀ K CX₀.Xbar, bcπ K₀ K CX₀.Xbar ⁻¹ᵁ CX₀.U)) :=
          isIntegral_specSections (CX₀.bcExt K) (HypCurve.bcExt_cusp K CX₀ hcX₀);
        IsGalois (coverObj FV')) := by
  -- the two base-change squares
  have SV := isPullback_specΓ (bcπ M₀ M' Xv) (isPullback_bcπ M₀ M' Xv) rfl hUv
  have SX := isPullback_specΓ (bcπ K₀ K CX₀.Xbar) (isPullback_bcπ K₀ K CX₀.Xbar) rfl
    (isAffineOpen_U CX₀ hcX₀)
  set aV := Spec.map ((bcπ M₀ M' Xv).appLE Uv (bcπ M₀ M' Xv ⁻¹ᵁ Uv) le_rfl)
  set aX := Spec.map ((bcπ K₀ K CX₀.Xbar).appLE CX₀.U (bcπ K₀ K CX₀.Xbar ⁻¹ᵁ CX₀.U) le_rfl)
  set sV' := Spec.map (CommRingCat.ofHom (algebraMap M' Γ(bcX M₀ M' Xv, bcπ M₀ M' Xv ⁻¹ᵁ Uv)))
  set sV := Spec.map (CommRingCat.ofHom (algebraMap M₀ Γ(Xv, Uv)))
  set sXK := Spec.map (CommRingCat.ofHom
    (algebraMap K Γ(bcX K₀ K CX₀.Xbar, bcπ K₀ K CX₀.Xbar ⁻¹ᵁ CX₀.U)))
  set sX := Spec.map (CommRingCat.ofHom (algebraMap K₀ Γ(CX₀.Xbar, CX₀.U)))
  have tK : specAlgebraMap K M' ≫ specAlgebraMap K₀ K = specAlgebraMap K₀ M' :=
    specAlgebraMap_comp_specAlgebraMap _ _ _
  have tM : specAlgebraMap M₀ M' ≫ specAlgebraMap K₀ M₀ = specAlgebraMap K₀ M' :=
    specAlgebraMap_comp_specAlgebraMap _ _ _
  -- `FV' : V' ⟶ X_K`
  have hw : (aV ≫ FV) ≫ sX = (sV' ≫ specAlgebraMap K M') ≫ specAlgebraMap K₀ K := by
    rw [Category.assoc, hFV, ← Category.assoc, SV.w, Category.assoc, Category.assoc]
    change sV' ≫ specAlgebraMap M₀ M' ≫ specAlgebraMap K₀ M₀ = _
    rw [tM, tK]
  set FV' := SX.lift (aV ≫ FV) (sV' ≫ specAlgebraMap K M') hw with hFV'
  have hFVa : FV' ≫ aX = aV ≫ FV := SX.lift_fst _ _ hw
  have hFVs : FV' ≫ sXK = sV' ≫ specAlgebraMap K M' := SX.lift_snd _ _ hw
  -- `T = Spec K ×_{K₀} Spec M₀` and `t : Spec M' ⟶ T`
  haveI : IsFiniteEtale (specAlgebraMap K₀ M₀) := isFiniteEtale_specAlgebraMap
  haveI : IsFiniteEtale (specAlgebraMap K M') := isFiniteEtale_specAlgebraMap
  let tT : Spec (.of M') ⟶ pullback (specAlgebraMap K₀ K) (specAlgebraMap K₀ M₀) :=
    pullback.lift (specAlgebraMap K M') (specAlgebraMap M₀ M') (tK.trans tM.symm)
  haveI : IsFiniteEtale (pullback.fst (specAlgebraMap K₀ K) (specAlgebraMap K₀ M₀)) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have htT : tT ≫ pullback.fst _ _ = specAlgebraMap K M' := pullback.lift_fst _ _ _
  haveI : IsFiniteEtale (tT ≫ pullback.fst _ _) := by rw [htT]; infer_instance
  haveI : IsFinite tT := IsFinite.of_comp tT (pullback.fst _ _)
  haveI : Etale tT := Etale.of_comp tT (pullback.fst _ _)
  haveI : IsFiniteEtale tT := ⟨⟩
  -- `P = V ×_X X_K ⟶ T`
  have hτ : (pullback.snd FV aX ≫ sXK) ≫ specAlgebraMap K₀ K =
      (pullback.fst FV aX ≫ sV) ≫ specAlgebraMap K₀ M₀ := by
    rw [Category.assoc, Category.assoc, ← SX.w, ← Category.assoc, ← pullback.condition,
      Category.assoc, hFV]
    rfl
  let τ : pullback FV aX ⟶ pullback (specAlgebraMap K₀ K) (specAlgebraMap K₀ M₀) :=
    pullback.lift _ _ hτ
  have Q1 : IsPullback (pullback.fst FV aX) τ sV (pullback.snd _ _) := by
    refine IsPullback.of_bot ?_ (pullback.lift_snd _ _ _).symm
      (IsPullback.of_hasPullback (specAlgebraMap K₀ K) (specAlgebraMap K₀ M₀)).flip
    have h := (IsPullback.of_hasPullback FV aX).paste_vert SX
    rw [pullback.lift_fst]
    convert h using 1
    exact hFV.symm
  -- `c : V' ⟶ P`
  let c : Spec Γ(bcX M₀ M' Xv, bcπ M₀ M' Xv ⁻¹ᵁ Uv) ⟶ pullback FV aX :=
    pullback.lift aV FV' hFVa.symm
  have hcf : c ≫ pullback.fst FV aX = aV := pullback.lift_fst _ _ _
  have hcs : c ≫ pullback.snd FV aX = FV' := pullback.lift_snd _ _ _
  have Q2 : IsPullback c sV' τ tT := by
    refine IsPullback.of_right ?_ ?_ Q1
    · rw [hcf, pullback.lift_snd]
      exact SV
    · apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
          ← Category.assoc, hcs, hFVs]
      · rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
          ← Category.assoc, hcf, SV.w]
  haveI : IsFiniteEtale c := MorphismProperty.of_isPullback (P := @IsFiniteEtale) Q2.flip
    inferInstance
  haveI : IsFiniteEtale FV' := by rw [← hcs]; infer_instance
  -- `c` is a monomorphism
  haveI : Mono c := ⟨fun {Z} a b hab ↦ by
    have h1 : a ≫ aV = b ≫ aV := by
      have := congrArg (· ≫ pullback.fst FV aX) hab
      simpa only [Category.assoc, hcf] using this
    have h2 : a ≫ FV' = b ≫ FV' := by
      have := congrArg (· ≫ pullback.snd FV aX) hab
      simpa only [Category.assoc, hcs] using this
    refine SV.hom_ext h1 (eq_of_comp_specMap_eq (CommRingCat.ofHom (algebraMap K M'))
      (CommRingCat.ofHom (algebraMap M₀ M')) hgen ?_ ?_)
    · change a ≫ sV' ≫ specAlgebraMap K M' = b ≫ sV' ≫ specAlgebraMap K M'
      rw [← hFVs, ← Category.assoc, h2, Category.assoc]
    · change a ≫ sV' ≫ specAlgebraMap M₀ M' = b ≫ sV' ≫ specAlgebraMap M₀ M'
      rw [← SV.w, ← Category.assoc, h1, Category.assoc]⟩
  refine ⟨FV', inferInstance, hFVs, hFVa, ?_⟩
  haveI := isIntegral_specSections CX₀ hcX₀
  haveI : IsIntegral (Spec Γ(bcX K₀ K CX₀.Xbar, bcπ K₀ K CX₀.Xbar ⁻¹ᵁ CX₀.U)) :=
    isIntegral_specSections (CX₀.bcExt K) (HypCurve.bcExt_cusp K CX₀ hcX₀)
  haveI := hgal
  haveI := hconn
  obtain ⟨v⟩ := hconn.toNonempty
  exact isGalois_coverObj_of_mono_pullback c hcs (geomPtResidue₂ v)

end CrossField

/-! ### Galois Belyi data under base change -/

section Main

variable {K₀ : Type u} [Field K₀] [CharZero K₀] (Ω₀ : Type u) [Field Ω₀] [Algebra K₀ Ω₀]
  {K : Type u} [Field K] [CharZero K] (Ω : Type u) [Field Ω] [Algebra K Ω] [Algebra K₀ K]
  [Algebra K₀ Ω] [IsScalarTower K₀ K Ω] [Algebra Ω₀ Ω] [IsScalarTower K₀ Ω₀ Ω]

attribute [local instance] isAlgClosure_of_isAlgebraic

/-- **Galois Belyi data base-change** ([AbsTopII] Cor 3.7, l.4735–4736: opens defined over a
smaller field): Galois Belyi data of an open `U_{X₀}` of `X₀` over `K₀` give Galois Belyi data of
`(U_{X₀})_K ⊆ (X₀)_K` over any extension field `K` of `K₀` (with compatible embeddings
`K₀ ⊆ Ω₀ ⊆ Ω`, `K ⊆ Ω`). The new Belyi field is the compositum `K·M₀ ⊆ Ω` (`compField`). -/
theorem hasGaloisBelyiData_bcExt (CX₀ : HypCurve K₀) (hcX₀ : (CX₀.U : Set CX₀.Xbar)ᶜ.Nonempty)
    (UX₀ : CX₀.Xbar.Opens) (hB : HasGaloisBelyiData Ω₀ CX₀ hcX₀ UX₀) :
    HasGaloisBelyiData Ω (CX₀.bcExt K) (HypCurve.bcExt_cusp K CX₀ hcX₀)
      (bcπ K₀ K CX₀.Xbar ⁻¹ᵁ UX₀) := by
  obtain ⟨M₀, _, _, _, _, _, _, D₀, m, hm, hVa₀, hU₀, hgal₀⟩ := hB
  let ι : M₀ →ₐ[K₀] Ω :=
    (IsScalarTower.toAlgHom K₀ Ω₀ Ω).comp (IsScalarTower.toAlgHom K₀ M₀ Ω₀)
  set M := compField K ι
  letI : Algebra M₀ M := compFieldAlgebra K ι
  haveI : IsScalarTower K₀ M₀ M := isScalarTower_compField K ι
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap K M).injective
  have hgen : ∀ (S : CommRingCat.{u}) (v w : CommRingCat.of M ⟶ S),
      CommRingCat.ofHom (algebraMap K M) ≫ v = CommRingCat.ofHom (algebraMap K M) ≫ w →
      CommRingCat.ofHom (algebraMap M₀ M) ≫ v = CommRingCat.ofHom (algebraMap M₀ M) ≫ w →
      v = w := fun S v w h₁ h₂ ↦
    CommRingCat.hom_ext (compField_ringHom_ext ι (fun k ↦ congrArg (fun φ ↦ φ.hom k) h₁)
      (fun a ↦ congrArg (fun φ ↦ φ.hom a) h₂))
  -- `V ⟶ X`
  have hconn : ConnectedSpace (Spec Γ(bcX M₀ M D₀.CW.Xbar,
      bcπ M₀ M D₀.CW.Xbar ⁻¹ᵁ D₀.UW (Fin.last D₀.r))) := by
    haveI := isIntegral_specSections (D₀.CV.bcExt M) (HypCurve.bcExt_cusp M D₀.CV D₀.hcV)
    change ConnectedSpace (Spec Γ((D₀.CV.bcExt M).Xbar, (D₀.CV.bcExt M).U))
    infer_instance
  obtain ⟨FV', hFVfin, hFVs, hFVa, hgal'⟩ :=
    exists_bcFV (M' := M) hgen CX₀ hcX₀ hVa₀ D₀.FV D₀.hFV hconn hgal₀
  -- `V ⟶ Q` and `β`
  obtain ⟨FQ', hFQfin, hFQ'⟩ := exists_bcSpecΓ_hom M₀ M hVa₀ (isAffineOpen_U D₀.CQ D₀.hcQ) D₀.FQ (by
      have h := D₀.hFQ
      rw [specMap_algebraMap_self, Category.comp_id] at h
      exact h)
  obtain ⟨β', hβfin, hβ'⟩ := exists_bcSpecΓ_hom M₀ M (isAffineOpen_U D₀.CW D₀.hcW)
    (isAffineOpen_U D₀.CP D₀.hcP) D₀.β (by
      have h := D₀.hβ
      rw [specMap_algebraMap_self, Category.comp_id] at h
      exact h)
  let D : BelyiData (M := M) (CX₀.bcExt K) :=
    { CQ := D₀.CQ.bcExt M
      hcQ := HypCurve.bcExt_cusp M D₀.CQ D₀.hcQ
      l := D₀.l
      UQ := fun i ↦ bcπ M₀ M D₀.CQ.Xbar ⁻¹ᵁ D₀.UQ i
      hUQ0 := by rw [D₀.hUQ0]; rfl
      hleQ := fun i _ hx ↦ D₀.hleQ i hx
      hmonoQ := fun i _ hx ↦ D₀.hmonoQ i hx
      hcUQ := fun i ↦ compl_nonempty_preimage_bcπ M₀ M _ (D₀.hcUQ i)
      hypQ := fun i ↦ hyp_bcX M₀ M _ _ (D₀.CQ.nonempty.mono (D₀.hleQ i)) (D₀.hypQ i)
      xQ := fun i ↦ haveI := D₀.ratQ i; ratLift M₀ M (D₀.xQ i)
      hxUQ := fun i ↦ by
        haveI := D₀.ratQ i
        change bcπ M₀ M D₀.CQ.Xbar (ratLift M₀ M (D₀.xQ i)) ∈ D₀.UQ i.succ
        rw [bcπ_ratLift]
        exact D₀.hxUQ i
      hxUQ' := fun i ↦ by
        haveI := D₀.ratQ i
        change bcπ M₀ M D₀.CQ.Xbar (ratLift M₀ M (D₀.xQ i)) ∉ D₀.UQ i.castSucc
        rw [bcπ_ratLift]
        exact D₀.hxUQ' i
      hxQ := fun i y hy ↦ by
        haveI := D₀.ratQ i
        exact eq_ratLift M₀ M (D₀.xQ i) (D₀.hxQ i hy)
      ratQ := fun i ↦ by
        haveI := D₀.ratQ i
        exact isIso_residueFieldMap_ratLift M₀ M (D₀.xQ i)
      h3Q := D₀.h3Q.trans (cuspDegree_le_bc M₀ M D₀.CQ.Xbar D₀.CQ.U D₀.CQ.nonempty)
      CW := D₀.CW.bcExt M
      hcW := HypCurve.bcExt_cusp M D₀.CW D₀.hcW
      r := D₀.r
      UW := fun i ↦ bcπ M₀ M D₀.CW.Xbar ⁻¹ᵁ D₀.UW i
      hUW0 := by rw [D₀.hUW0]; rfl
      hleW := fun i _ hx ↦ D₀.hleW i hx
      hmonoW := fun i _ hx ↦ D₀.hmonoW i hx
      hcUW := fun i ↦ compl_nonempty_preimage_bcπ M₀ M _ (D₀.hcUW i)
      hypW := fun i ↦ hyp_bcX M₀ M _ _ (D₀.CW.nonempty.mono (D₀.hleW i)) (D₀.hypW i)
      xW := fun i ↦ haveI := D₀.ratW i; ratLift M₀ M (D₀.xW i)
      hxUW := fun i ↦ by
        haveI := D₀.ratW i
        change bcπ M₀ M D₀.CW.Xbar (ratLift M₀ M (D₀.xW i)) ∈ D₀.UW i.succ
        rw [bcπ_ratLift]
        exact D₀.hxUW i
      hxUW' := fun i ↦ by
        haveI := D₀.ratW i
        change bcπ M₀ M D₀.CW.Xbar (ratLift M₀ M (D₀.xW i)) ∉ D₀.UW i.castSucc
        rw [bcπ_ratLift]
        exact D₀.hxUW' i
      hxW := fun i y hy ↦ by
        haveI := D₀.ratW i
        exact eq_ratLift M₀ M (D₀.xW i) (D₀.hxW i hy)
      ratW := fun i ↦ by
        haveI := D₀.ratW i
        exact isIso_residueFieldMap_ratLift M₀ M (D₀.xW i)
      FV := FV'
      finFV := hFVfin
      hFV := hFVs
      FQ := FQ'
      finFQ := hFQfin
      hFQ := by rw [specMap_algebraMap_self, Category.comp_id]; exact hFQ'
      β := β'
      finβ := hβfin
      hβ := by rw [specMap_algebraMap_self, Category.comp_id]; exact hβ'
      finDim := inferInstance }
  have hVa : IsAffineOpen (D.UW (Fin.last D.r)) :=
    isAffineOpen_of_isPullback (bcπ M₀ M D₀.CW.Xbar) (isPullback_bcπ M₀ M D₀.CW.Xbar) rfl hVa₀
  refine ⟨M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, D, m, hm, hVa, ?_, hgal'⟩
  -- `U = V ×_X U_X` after base change
  have hX := isAffineOpen_U CX₀ hcX₀
  have hXK := isAffineOpen_U (CX₀.bcExt K) (HypCurve.bcExt_cusp K CX₀ hcX₀)
  have e1 : ∀ t, hVa₀.fromSpec
      (Spec.map ((bcπ M₀ M D₀.CW.Xbar).appLE _ (bcπ M₀ M D₀.CW.Xbar ⁻¹ᵁ D₀.UW (Fin.last D₀.r))
        le_rfl) t) = bcπ M₀ M D₀.CW.Xbar (hVa.fromSpec t) := fun t ↦ by
    rw [← Scheme.Hom.comp_apply]
    exact (congrArg (fun φ ↦ φ t) (IsAffineOpen.SpecMap_appLE_fromSpec _ hVa₀ hVa le_rfl)).trans
      (Scheme.Hom.comp_apply _ _ t)
  have e2 : ∀ s, hX.fromSpec
      (Spec.map ((bcπ K₀ K CX₀.Xbar).appLE CX₀.U (bcπ K₀ K CX₀.Xbar ⁻¹ᵁ CX₀.U) le_rfl) s) =
        bcπ K₀ K CX₀.Xbar (hXK.fromSpec s) := fun s ↦ by
    rw [← Scheme.Hom.comp_apply]
    exact (congrArg (fun φ ↦ φ s) (IsAffineOpen.SpecMap_appLE_fromSpec _ hX hXK le_rfl)).trans
      (Scheme.Hom.comp_apply _ _ s)
  change bcπ M₀ M D₀.CW.Xbar ⁻¹ᵁ D₀.UW ⟨D₀.r - m, by omega⟩ =
    hVa.fromSpec ''ᵁ (FV' ⁻¹ᵁ (hXK.fromSpec ⁻¹ᵁ (bcπ K₀ K CX₀.Xbar ⁻¹ᵁ UX₀)))
  have k : ∀ t, D₀.FV (Spec.map ((bcπ M₀ M D₀.CW.Xbar).appLE _
      (bcπ M₀ M D₀.CW.Xbar ⁻¹ᵁ D₀.UW (Fin.last D₀.r)) le_rfl) t) =
      Spec.map ((bcπ K₀ K CX₀.Xbar).appLE CX₀.U (bcπ K₀ K CX₀.Xbar ⁻¹ᵁ CX₀.U) le_rfl) (FV' t) :=
    fun t ↦ by
      have k := Scheme.Hom.comp_apply FV'
        (Spec.map ((bcπ K₀ K CX₀.Xbar).appLE CX₀.U (bcπ K₀ K CX₀.Xbar ⁻¹ᵁ CX₀.U) le_rfl)) t
      rw [hFVa, Scheme.Hom.comp_apply] at k
      exact k
  rw [hU₀]
  ext x
  constructor
  · rintro ⟨s, hs, hsx⟩
    have hxV : x ∈ Set.range hVa.fromSpec := by
      rw [hVa.range_fromSpec]
      change bcπ M₀ M D₀.CW.Xbar x ∈ (D₀.UW (Fin.last D₀.r) : Set D₀.CW.Xbar)
      rw [← hsx, ← hVa₀.range_fromSpec]
      exact Set.mem_range_self s
    obtain ⟨t, rfl⟩ := hxV
    refine ⟨t, ?_, rfl⟩
    have h2 : Spec.map ((bcπ M₀ M D₀.CW.Xbar).appLE _
        (bcπ M₀ M D₀.CW.Xbar ⁻¹ᵁ D₀.UW (Fin.last D₀.r)) le_rfl) t = s :=
      hVa₀.fromSpec.isOpenEmbedding.injective ((e1 t).trans hsx.symm)
    change bcπ K₀ K CX₀.Xbar (hXK.fromSpec (FV' t)) ∈ UX₀
    rw [← e2, ← k, h2]
    exact hs
  · rintro ⟨t, ht, rfl⟩
    refine ⟨_, ?_, e1 t⟩
    change hX.fromSpec (D₀.FV (Spec.map ((bcπ M₀ M D₀.CW.Xbar).appLE _
      (bcπ M₀ M D₀.CW.Xbar ⁻¹ᵁ D₀.UW (Fin.last D₀.r)) le_rfl) t)) ∈ UX₀
    rw [k, e2]
    exact ht

end Main

/-! ### Opens of the base-changed curve -/

section BcOpen

variable {K₀ : Type u} [Field K₀] [CharZero K₀] (K : Type u) [Field K] [Algebra K₀ K]
  {CX₀ : HypCurve K₀} {UX₀ : CX₀.Xbar.Opens}

/-- `U_{X₀} ⊆ X₀` gives `(U_{X₀})_K ⊆ (X₀)_K`. -/
lemma preimage_bcπ_le_U (hUX₀ : UX₀ ≤ CX₀.U) : bcπ K₀ K CX₀.Xbar ⁻¹ᵁ UX₀ ≤ (CX₀.bcExt K).U :=
  fun _ hx ↦ hUX₀ hx

/-- A nonempty open `U_{X₀}` has nonempty base change `(U_{X₀})_K`. -/
lemma preimage_bcπ_nonempty (hne : (UX₀ : Set CX₀.Xbar).Nonempty) :
    ((bcπ K₀ K CX₀.Xbar ⁻¹ᵁ UX₀ : (CX₀.bcExt K).Xbar.Opens) : Set (CX₀.bcExt K).Xbar).Nonempty :=
  nonempty_preimage_bcπ K₀ K CX₀.Xbar hne

end BcOpen

/-! ### Opens defined over a number field -/

section NumberField

variable {K : Type u} [Field K] [CharZero K] (Ω : Type u) [Field Ω] [Algebra K Ω]
  [IsAlgClosed Ω]

/-- **Galois Belyi data of opens defined over a number field** ([AbsTopII] Cor 3.7,
l.4735–4736): for an affine hyperbolic curve `X₀` over a number field `K₀ ⊆ K` with a Galois Belyi
input `S` (a Galois cover `V → X₀` of strictly Belyi type, over a number field `M`) and a
nonempty open `U_{X₀} ⊆ X₀`, the open `(U_{X₀})_K` of `(X₀)_K` admits Galois Belyi data over any
field `K ⊇ K₀` of characteristic `0` (e.g. a finite extension of `ℚ_p`). -/
theorem hasGaloisBelyiData_bcExt_numberField {K₀ M : Type u} [Field K₀] [NumberField K₀]
    [Field M] [NumberField M] [Algebra K₀ M] [Algebra K₀ K] {CX₀ : HypCurve K₀}
    (hcX₀ : (CX₀.U : Set CX₀.Xbar)ᶜ.Nonempty) (S : GaloisBelyiInput CX₀ M)
    (UX₀ : CX₀.Xbar.Opens) (hUX₀ : UX₀ ≤ CX₀.U) (hne : (UX₀ : Set CX₀.Xbar).Nonempty) :
    HasGaloisBelyiData Ω (CX₀.bcExt K) (HypCurve.bcExt_cusp K CX₀ hcX₀)
      (bcπ K₀ K CX₀.Xbar ⁻¹ᵁ UX₀) := by
  letI : Algebra K₀ Ω := ((algebraMap K Ω).comp (algebraMap K₀ K)).toAlgebra
  haveI : IsScalarTower K₀ K Ω := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  -- `Ω₀`: the algebraic closure of `K₀` in `Ω`
  let Ω₀ := algebraicClosure K₀ Ω
  haveI : IsAlgClosed Ω₀ := (inferInstance : IsAlgClosure K₀ Ω₀).isAlgClosed
  haveI : CharZero Ω₀ := charZero_of_injective_algebraMap (algebraMap K₀ Ω₀).injective
  haveI : Algebra.IsAlgebraic K₀ M := Algebra.IsAlgebraic.tower_top (K := ℚ) K₀
  letI : Algebra M Ω₀ := (IsAlgClosed.lift (R := K₀) (S := M) (M := Ω₀)).toRingHom.toAlgebra
  haveI : IsScalarTower K₀ M Ω₀ := IsScalarTower.of_algebraMap_eq fun x ↦
    ((IsAlgClosed.lift (R := K₀) (S := M) (M := Ω₀)).commutes x).symm
  haveI : Algebra.IsAlgebraic M Ω₀ := Algebra.IsAlgebraic.tower_top (K := K₀) M
  exact hasGaloisBelyiData_bcExt Ω₀ Ω CX₀ hcX₀ UX₀
    (hasGaloisBelyiData Ω₀ hcX₀ S UX₀ hUX₀ hne)

end NumberField

end CurvesJacobian.Cusp

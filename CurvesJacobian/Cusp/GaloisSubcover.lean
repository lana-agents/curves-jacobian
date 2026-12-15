/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import CurvesJacobian.Cusp.GaloisOfNormal

/-!
# Connected subcovers of a pulled-back Galois cover are Galois (MR9, T2c)

Let `p : V ⟶ X` be a finite étale Galois cover, `j : Y ⟶ X` a morphism of connected schemes and
`p' : U ⟶ Y` a connected finite étale cover which factors through a **monomorphism**
`c : U ⟶ V ×_X Y` over `Y` (e.g. a connected component of the pullback). Then `p'` is Galois
(`CurvesJacobian.Cusp.isGalois_coverObj_of_mono_pullback`).

Proof: the fibre map of `c` is injective and `π₁ᵉᵗ(Y)`-equivariant, and `π₁ᵉᵗ(Y)` acts on the
fibre of `V ×_X Y` through `π₁ᵉᵗ(j)` (`pullbackFiberIso`). So the stabiliser of a point of the
fibre of `U` is the preimage under `π₁ᵉᵗ(j)` of a stabiliser in `π₁ᵉᵗ(X)`, which is normal since
`p` is Galois; this stabiliser is the image of `π₁ᵉᵗ(U)`
(`range_fundamentalGroupMap_of_isFiniteEtale'`), and a connected cover with normal image is Galois
(`isGalois_coverObj_of_normal_range`).

No surjectivity of `π₁ᵉᵗ(j)` is needed (unlike `range_fundamentalGroupMap_of_isPullback`); this
is the case of a base change along a non-algebraic field extension, e.g. a number field into a
finite extension of `ℚ_p`.
-/

open CategoryTheory Limits PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

universe u

noncomputable section

namespace CurvesJacobian.Cusp

variable {X Y V U : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The fibre map of a morphism of finite étale `Y`-schemes whose underlying morphism is a
monomorphism is injective. -/
lemma fiber_map_injective_of_mono {A B : FiniteEtale Y} (c : A ⟶ B) [Mono c.left]
    (y : Spec (.of Ω) ⟶ Y) : Function.Injective ((fiber y).map c) := by
  intro a b hab
  apply (fiberObjEquivHom y A).injective
  have h := (fiberObjEquivHom_naturality y c a).trans
    ((congrArg (fiberObjEquivHom y B) hab).trans (fiberObjEquivHom_naturality y c b).symm)
  ext1
  exact (cancel_mono c.left).1 (congrArg CommaMorphism.left h)

/-- **A cover factoring monomorphically through the pullback of a Galois cover is Galois.** For
`p : V ⟶ X` finite étale with `coverObj p` Galois, `j : Y ⟶ X`, and a connected finite étale
`p' : U ⟶ Y` with a monomorphism `c : U ⟶ V ×_X Y` over `Y`, `coverObj p'` is Galois. -/
theorem isGalois_coverObj_of_mono_pullback [ConnectedSpace X] [ConnectedSpace Y]
    [ConnectedSpace U] {p : V ⟶ X} [IsFiniteEtale p] {j : Y ⟶ X} {p' : U ⟶ Y}
    [IsFiniteEtale p'] (c : U ⟶ Limits.pullback p j) [Mono c]
    (hc : c ≫ Limits.pullback.snd p j = p') [IsGalois (coverObj p)]
    (u : Spec (.of Ω) ⟶ U) : IsGalois (coverObj p') := by
  set y : Spec (.of Ω) ⟶ Y := u ≫ p'
  set η : Spec (.of Ω) ⟶ X := y ≫ j
  let cObj : coverObj p' ⟶ (FiniteEtale.pullback j).obj (coverObj p) :=
    MorphismProperty.Over.homMk c hc trivial
  haveI : Mono cObj.left := ‹Mono c›
  let e := pullbackFiberIso j (rfl : y ≫ j = η)
  let a : (fiber y).obj (coverObj p') := coverPt p' u rfl
  let b := (fiber y).map cObj a
  have hinj := fiber_map_injective_of_mono cObj y
  have hstab : MulAction.stabilizer π₁ᵉᵗ(y) a =
      (MulAction.stabilizer π₁ᵉᵗ(η) (e.hom.app (coverObj p) b)).comap
        (fundamentalGroupMap j (rfl : y ≫ j = η)).toMonoidHom := by
    ext σ
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
    change σ.hom.app _ a = a ↔
      (fiberAutMap e σ).hom.app (coverObj p) (e.hom.app (coverObj p) b) = e.hom.app _ b
    rw [fiberAutMap_hom_app_apply]
    have he : e.inv.app (coverObj p) (e.hom.app (coverObj p) b) = b :=
      FintypeCat.hom_inv_id_apply (e.app (coverObj p)) b
    rw [he]
    have hnat : σ.hom.app _ b = (fiber y).map cObj (σ.hom.app _ a) :=
      (FunctorToFintypeCat.naturality (fiber y) (fiber y) σ.hom cObj a)
    rw [hnat]
    constructor
    · intro h
      rw [h]
    · intro h
      have h' := congrArg (e.inv.app (coverObj p)) h
      have hie : ∀ z, e.inv.app (coverObj p) (e.hom.app (coverObj p) z) = z := fun z ↦
        FintypeCat.hom_inv_id_apply (e.app (coverObj p)) z
      rw [hie, hie] at h'
      exact hinj h'
  refine isGalois_coverObj_of_normal_range u (rfl : u ≫ p' = y) ?_
  rw [range_fundamentalGroupMap_of_isFiniteEtale' p' u rfl]
  change (MulAction.stabilizer π₁ᵉᵗ(y) a).Normal
  rw [hstab]
  haveI := stabilizer_normal_of_isGalois (fiber η) (coverObj p) (e.hom.app (coverObj p) b)
  exact Subgroup.Normal.comap inferInstance _

end CurvesJacobian.Cusp

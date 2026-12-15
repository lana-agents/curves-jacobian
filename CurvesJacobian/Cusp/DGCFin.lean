/-
Copyright (c) 2026 LANA Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LANA Project
-/
import CurvesJacobian.LocAn.ExistsAssembly

/-!
# The rel-isom-DGC over the finite extensions of a field

The algorithms of [AbsTopII] Cor 3.7, 3.8 (MR8) for an affine hyperbolic curve `X` over a field
`K` of characteristic zero only use the existence half of the rel-isom-DGC
(`Belyi.Anabelian.RelIsomDGC.Exists`) over the fields of definition of the geometric models of
the chain objects, which are finite extensions of `K`. `RelIsomDGCFin K` is this hypothesis.

It holds for a number field `K` if the rel-isom-DGC holds over all number fields
(`RelIsomDGCFin.of_numberField`, the form of MR8's `hDGC`), and for a finite extension `K` of
`ℚ_p` if it holds over all finite extensions of `ℚ_p` (`RelIsomDGCFin.of_padic`, the hypothesis
form of `CurvesJacobian.LocAn.relIsomDGC_exists_mlf`). Both are the same literature theorem
([LocAn] Thm A / [Mzk5] Thm 4.12 over sub-`p`-adic fields, [AbsTopI] Ex 4.8 (i)).
-/

open Belyi.Anabelian

universe u

namespace CurvesJacobian.Cusp

/-- **The rel-isom-DGC (existence half) over all finite extensions of `K`.** -/
def RelIsomDGCFin (K : Type u) [Field K] : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] [Algebra K k] [FiniteDimensional K k],
    RelIsomDGC.Exists k

namespace RelIsomDGCFin

variable {K : Type u} [Field K]

/-- `RelIsomDGCFin` passes to finite extensions. -/
theorem trans (h : RelIsomDGCFin K) (K' : Type u) [Field K'] [Algebra K K']
    [FiniteDimensional K K'] : RelIsomDGCFin K' := by
  intro k _ _ _ _
  letI : Algebra K k := ((algebraMap K' k).comp (algebraMap K K')).toAlgebra
  haveI : IsScalarTower K K' k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : FiniteDimensional K k := Module.Finite.trans K' k
  exact h k

/-- The rel-isom-DGC over `K` itself. -/
theorem self [CharZero K] (h : RelIsomDGCFin K) : RelIsomDGC.Exists K := h K

/-- **Number fields**: the rel-isom-DGC over all number fields gives `RelIsomDGCFin K`. -/
theorem of_numberField [NumberField K]
    (hDGC : ∀ (k : Type u) [Field k] [NumberField k], RelIsomDGC.Exists k) :
    RelIsomDGCFin K := by
  intro k _ _ _ _
  haveI : NumberField k := { to_finiteDimensional := Module.Finite.trans K k }
  exact hDGC k

/-- **Finite extensions of `ℚ_p`**: the rel-isom-DGC over all finite extensions of `ℚ_p` (the
hypothesis form of `CurvesJacobian.LocAn.relIsomDGC_exists_mlf`) gives `RelIsomDGCFin K`. -/
theorem of_padic (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
    (hDGC : LocAn.ForallMLF.{u} p fun L _ _ ↦ RelIsomDGC.Exists L) : RelIsomDGCFin K := by
  intro k _ _ _ _
  letI : Algebra ℚ_[p] k := ((algebraMap K k).comp (algebraMap ℚ_[p] K)).toAlgebra
  haveI : IsScalarTower ℚ_[p] K k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  haveI : FiniteDimensional ℚ_[p] k := Module.Finite.trans K k
  exact hDGC k

end RelIsomDGCFin

end CurvesJacobian.Cusp

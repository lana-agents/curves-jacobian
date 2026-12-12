# Blueprint: curves-jacobian

Status keys: **done** (proved, no `sorry`), **wip**, **planned**.

| # | content | status |
|---|---|---|
| CJ0 | skeleton | done |
| CJ1 | Serre's criterion for Noetherian domains (Stacks 031S, 031T), associated-primes form | **done** |

### CJ1 (done) — `CurvesJacobian/CommAlg/SerreCriterion.lean`

* `AssPrimesHeightOne A` ((S₂): associated primes of `A ⧸ (a)`, `a ≠ 0`, have height 1);
  `RegularInCodimOne A` ((R₁): `A_𝔭` DVR for `ht 𝔭 = 1`).
* `isIntegrallyClosed_iff_regularInCodimOne_and_assPrimesHeightOne` (Stacks 031S for domains).
* `mem_range_of_forall_height_eq_one`: (S₂) ⇒ `A = ⋂_{ht 𝔭 = 1} A_𝔭`; normal case
  `mem_range_of_forall_height_eq_one_of_isIntegrallyClosed` (Stacks 031T (2)).
* `isIntegrallyClosed_of_assPrimesHeightOne`: (S₂) + height-one localisations integrally closed ⇒ normal.
* Divergence: (S₂) is in associated-primes form, not depth form (no depth in Mathlib); CJ2 links them.

| CJ2 | depth of Noetherian local rings, (R_k)/(S_k) (Stacks 031P), regular ⇒ normal | **done** (for domains) |

### CJ2a (done) — `CurvesJacobian/CommAlg/SerreS2.lean`

* `DepthGeTwo B` (maximal ideal contains a `B`-regular sequence of length 2, i.e. depth ≥ 2 in
  the sense of Stacks 00LI with Mathlib's `IsRegular` = Stacks 00LF); `SerreS2 A` (depth `A_𝔭 ≥ 2`
  for `ht 𝔭 ≥ 2`; for a domain this is Stacks 031P (S₂)).
* `serreS2_iff_assPrimesHeightOne` (Noetherian domains), elementary (no `Ext`); key lemma
  `mem_span_of_isWeaklyRegular_pair`.
* `isIntegrallyClosed_iff_regularInCodimOne_and_serreS2`: **Serre's criterion** for Noetherian
  domains in the depth form of Stacks 031S.
* `SerreR1 A` (Stacks 031P (R₁): `A_𝔭` regular for `ht 𝔭 ≤ 1`, Mathlib `IsRegularLocalRing`),
  `serreR1_iff_regularInCodimOne`, and `isIntegrallyClosed_iff_serreR1_and_serreS2`: Stacks 031S
  verbatim for Noetherian domains.

### CJ2b (done) — `CurvesJacobian/CommAlg/RegularLocal.lean`

* `isRegularLocalRing_quotient_span_singleton`: `x ∈ 𝔪 \ 𝔪²` ⇒ `R ⧸ (x)` regular local,
  `dim R ⧸ (x) + 1 = dim R`.
* `IsRegularLocalRing.isDomain` (Stacks 00NP).
* `depthGeTwo_of_isRegularLocalRing` (dim ≥ 2 ⇒ depth ≥ 2; part of Stacks 00NQ).
* `isIntegrallyClosed_of_isRegularRing`: a regular domain is normal (Stacks 0567).

### CJ2c (done) — `CurvesJacobian/CommAlg/Depth.lean`

* `depth I M : ℕ∞` (Stacks 00LI), `SerreS k A` (Stacks 031P (S_k)).
* `depthGeTwo_iff`, `one_le_depth_of_isDomain`, `serreS_two_iff_serreS2`.
* `isIntegrallyClosed_iff_serreR1_and_serreS_two`: Stacks 031S with the definitions of Stacks
  031P, for Noetherian domains. (Non-domain Noetherian rings: not done.)


| CJ3 | normal Noetherian 1-dimensional schemes, closed points of curves ↔ places | **done** (points ↔ places) |

### CJ3a (done) — `CurvesJacobian/Scheme/ValuationPoints.lean`

For `X` integral with all stalks valuation rings, `K = K(X)`:
* `stalkValuationSubring hX x : ValuationSubring K` (the stalk `𝒪_{X,x}`);
* `stalkValuationSubring_injective` (`X` separated; valuative criterion, Stacks 01KZ);
* `exists_stalkValuationSubring_eq` (`π : X ⟶ Y` universally closed; Stacks 01KF + domination);
* `pointEquivValuationSubring : X ≃ {O // ExtendsOver π O}`.

### CJ3b (done) — `CurvesJacobian/Scheme/CurvePlaces.lean` (depends on belyi, weil-curves)

* `extendsOver_iff`: over `Spec k`, `ExtendsOver ↔ k ⊆ O` (belyi's `Algebra k K(X)`).
* `pointEquivValuationSubringOver`: `X ≃ {O : ValuationSubring K(X) // k ⊆ O}`.
* `stalkValuationSubring_eq_top_iff`: `𝒪_{X,x} = K(X) ↔ x` generic.
* `curvePlaceEquiv`: for `IsCurveOver k X`, `k` perfect: non-generic points of `X` ≃
  `WeilCurves.FunctionField.Place k K(X)`, `x ↦ 𝒪_{X,x}`.

### CJ4a (done) — `CurvesJacobian/FunctionField/OfSmooth.lean`, `Scheme/CurveFunctionField.lean`

* Algebra: for `A` a standard smooth domain of relative dimension 1 over a perfect field:
  `krullDimLE_one_of_smooth`, `exists_transcendental_of_smooth` (Kähler rank 1 vs. Ω = 0 for
  finite separable fields), `exists_finite_injective_mvPolynomial_fin_one` (Noether
  normalisation + going-up), `isFunctionField_of_smooth`.
* Schemes: instance `isFunctionField_functionField` (`IsCurveOver k X`, `k` perfect ⇒
  `IsFunctionField k K(X)`), `curveGenus`, `curve_riemannRoch`, `curve_deg_canonical`
  (weil-curves Riemann–Roch transported to curves).

### CJ4b (part 1, done) — `CurvesJacobian/Scheme/ConstantField.lean`

* `mem_range_algebraMap_of_isAlgebraic`: for `X` geometrically integral over a field `k`, `k` is
  algebraically closed in `K(X)` (via belyi's `isDomain_tensorProduct_of_geometricallyIntegral`:
  `L ⊗_k L` is a finite-dimensional domain, hence `L = k`). So `curveGenus` is the usual genus.
* Done in JAC2: `curveGenus = dim Ȟ¹(U, V; 𝒪_X)` for every two-affine cover
  (`finrank_cechH1_eq_curveGenus`). Open: divisors on `X`
  vs. Mathlib's `AlgebraicCycle`.
| CJ4 | comparison with weil-curves (places, divisors, ℓ(D)); genus = h¹(O) | **done** (h¹(𝒪) = g via two-affine Čech, JAC2) |
| CJ5 | canonical embedding, hyperelliptic curves, Hurwitz bound, Bertini | planned |
| CJ6 | Kummer sequence, Pic = H¹(G_m), H²(X_k̄, μ_n) ≅ Z/n via degree | **wip** |

### CJ6a (done) — `CurvesJacobian/Etale/KummerCover.lean`

* `kummerPair`, `kummerPresentation`, `etale_kummer`: `R[T]/(Tⁿ - u)` is standard étale for
  `n, u` units; `faithfullyFlat_kummer` (free of rank `n`); `root_pow_kummer`. The local input of
  the Kummer sequence (Stacks 03PK).

### CJ6b (done) — `CurvesJacobian/Etale/Gm.lean`, `Etale/Kummer.lean`

* `isSheaf_gammaType` (`Γ` represented by `Spec ℤ[T]`, étale topology subcanonical),
  `isSheaf_units`, `gmBig` + `isSheaf_gmBig`, continuity of `etaleForget X : X.Etale ⥤ Scheme`,
  `Gm X : Sheaf X.smallEtaleTopology Ab`.
* `kummerMap X n = n • 𝟙`, `isLocallySurjective_kummerMap`, `epi_kummerMap`, `mu X n`,
  `kummer_shortExact`: `0 → μₙ → 𝔾ₘ → 𝔾ₘ → 0` short exact for `n` invertible on `X`
  (Stacks 03PK).

### CJ6c (done) — `CurvesJacobian/Etale/KummerCohomology.lean`

* `isTerminal_etaleTerminal`, `H0GmEquiv : H⁰(X, 𝔾ₘ) ≃+ Γ(X, 𝒪)ˣ`, `kummerδ`, and the exactness
  of the Kummer long exact sequence `kummer_exact_Gm`, `kummer_exact_δ`, `kummer_exact_mu`.
* Next (large): Hilbert 90 `H¹(X_et, 𝔾ₘ) = Pic X`; `H²(X_k̄, 𝔾ₘ) = 0` for curves (Tsen);
  then `H²(X_k̄, μₙ) ≅ Pic(X_k̄)/n ≅ ℤ/n` via degree; `H¹(X_et, 𝔾ₘ) = Pic X` needs invertible sheaves (tensor product of sheaves of modules
  is not in Mathlib: presheaf-level only) — large.
| CJ7 | Picard group of schemes, Picard functor, representability | **wip** (divisor-level Pic of curves done) |

### CJ7a (done) — `CurvesJacobian/Scheme/CurvePic.lean` (weil-curves pinned 58b577b)

* `ClosedPoint X`, `isClosed_singleton_iff` (closed ⇔ non-generic), `CurveDivisor X`,
  `divisorEquiv : CurveDivisor X ≃+ Divisor k K(X)`, `pointDegree`, `CurveDivisor.deg`.
* `curveDiv f` with `curveDiv_apply` (ord at the place of `x`), `curveDiv_mul`, `deg_curveDiv`,
  `mem_stalk_iff` (`f ∈ 𝒪_{X,x} ↔ ord_x f ≥ 0`).
* `CurvePic X := CurveDivisor X ⧸ curvePrincipal`, `curvePicEquiv : CurvePic X ≃+ Pic k K(X)`,
  `CurvePic.deg`, `CurvePic0 := ker deg`.
* `Scheme/PointDegree.lean`: `pointDegree_eq_finrank` — `deg x = [κ(x) : k]` for the scheme residue
  field (`stalkRingEquiv`: stalk ≅ valuation ring of the place, compatibly with `k`).
* Not done: invertible sheaves / `H¹(X_et, 𝔾ₘ)` comparison, Picard functor (large).
| CJ8 | Jacobian as abelian variety, J[n], theta divisor | **wip** (Pic[n] ≅ unramified μₙ-characters done; CJ-plan §10–11) |

### CJ8a (done) — `CurvesJacobian/FunctionField/KummerPic.lean`

* `kummerClasses k K n` (`f` with `div f ∈ n • Div`), `kummerToPic` (`f ↦ [D]`, `n • D = div f`),
  `kummerToPic_surjective`, `ker_kummerToPic` (constants · `n`-th powers), `picTorsionEquiv`:
  `kummerClasses ⧸ (constants + n-th powers) ≃+ Pic(K)[n]`; `deg_eq_zero_of_mem_picTorsion`.
  Divisor-level half of Milne AV III.9.2. Next: Kummer extensions `K(f^{1/n})` unramified ⇔
  `div f ∈ n • Div`, and the link to `π₁` (pi1). The count `n^{2g}` is open (§10).

### CJ8b (wip) — Kummer covers and inertia

* `FunctionField/KummerInertia.lean` (done): `IsInertial`, `LiesOverPlace`,
  `inertial_fixes_kummerRoot` — for `k` algebraically closed, `n` invertible, `yⁿ = f`,
  `n ∣ ord_P f`: every automorphism inertial at a valuation ring `W | P` fixes `y`.
* `Galois/FunctionFieldF.lean` (deps pi1 8e0239a, continuous-kummer-theory e3fc64c):
  `isFunctionField_F` (the function field `F = Ω^H` of the Galois model is a weil-curves function
  field over `k`), `exists_valuationSubring_liesOver` (places of `F` extend to `Ω`).
* `Galois/UnramifiedKummer.lean`: `IsUnramifiedKummer D n v` (Kummer class trivial on all inertia
  groups of places `W ⊇ k`) and `isUnramifiedKummer_iff`: `↔ ∀ P, n ∣ ord_P v` — via
  continuous-kummer-theory's `evalTriv_res_kummer_eq_zpow` and `evalTriv_kummer_surjective`.
* `Galois/PicTorsion.lean` (done): `unramifiedChars D n ≤ H¹(Gal(Ω/F), μₙ)` (classes trivial on
  the inertia of every place `W ⊇ k` — characters of `Π_X = H ⧸ ⟨⟨all inertia⟩⟩`), and for `k`
  algebraically closed `picTorsionEquivUnramified : Pic(F)[n] ≃+ Additive (unramifiedChars D n)`
  — Milne AV III.9.2 for curves in the Galois model.
* `Galois/PiCharacters.lean` (done): `SAll D` (inertia of all places, in `H`), `PiX D = H ⧸
  ⟨⟨SAll D⟩⟩`, `unramifiedCharsEquiv : unramifiedChars D n ≃* ContinuousMonoidHom (PiX D) μₙ`,
  `picTorsionEquivPiChars : Pic(F)[n] ≃+ Additive (ContinuousMonoidHom Π_X μₙ)`.
* Open (π₁ track, PI1TOP): `Π_X ≅ π₁ᵉᵗ` of the proper scheme `X`; the count `n^{2g}`.
| CJ9 | stable curves over DVRs, log structures | planned |
| CJ10 | Néron models, Raynaud extension | planned |
| CJ11 | fppf Kummer map for formal groups | planned |

### JAC (Jacobian via the Picard functor; plan `iut-scratch/multiradial/JAC-plan.md`, taxis #2397)

* JAC0 (done) — `Picard/Tensor`, `LineBundle`, `Dual`, `PicGroup`, `Small`, `Pullback`, `PicMap`,
  `PicSpec`, `PicSpecEquiv`: `X.Pic : Type u` with `Pic.map`, `picSpecEquiv`.
* JAC1 (done: definition, sums, base change, degree) — `Picard/RelEffCartier.lean`,
  `Picard/RelEffCartierBaseChange.lean`, `Picard/PushoutAlgebra.lean`:
  `RelEffCartier f` (Stacks 062T), `add` (0B8U); `baseChange` (Stacks 056Q): the ideal is
  `D.ideal.comap (X_T → X)`, on `W ×_V V'` generated by `a ⊗ 1` (`ideal_comap_of_le`: the pulled
  back ideal on affines is the extension), `a ⊗ 1` a nonzerodivisor because `Γ(W)/a` is
  `Γ(V)`-flat (`isSMulRegular_inl_of_isPushout`, via `lTensor_injective_of_exact_of_flat`),
  `D_T → T` flat by pullback pasting; `degree_baseChange` (Mathlib `finrank_of_isPullback`).
  JAC1c (part): `Picard/CartierCriterion`, `CartierChart`, `CartierCurve`, `RelEffCartierCurve`:
  `RelEffCartier.ofFiniteFlat` — on `C ×_k T` (C a curve over perfect k, T any k-scheme) a closed
  subscheme finite, flat and lfp over `T` is a relative effective Cartier divisor (0B9D, (1)⇒(2)),
  via an étale coordinate near the point, a big affine chart flat over `k[u]`, and an algebraic
  local criterion (Nakayama in `B_q`, fibre ring with principal maximal ideal).
  Open: the converse (0B9D (2)⇒(1), proper case), `ofSection`; divisors over `k̄` ↔ CJ7a.
* JAC2 (part 1, done) — `Picard/CurveCover.lean`, `Picard/CechBaseChange.lean`,
  `FunctionField/CechGenus.lean`, `Picard/CurveGenus.lean` (dep. formal-schemes 0be7863 for
  `TwoCech`):
  - `IsCurveOver.exists_finite_to_P1`, `exists_two_affine_cover` (belyi's `homOfFunctionField`),
    `isAffineOpen_inf`;
  - `IsCurveOver.isIso_appTop` (`Γ(X, 𝒪) = k`) and `isIso_app_pullback_snd`
    (`𝒪_T(W) ≅ 𝒪_{X_T}(f_T⁻¹W)` for every `k`-scheme `T`, `W` qcqs: flat base change 02KH +
    `Γ(X, 𝒪) = k`, as in the proof of 0B9U, giving the hypothesis of 0B9N);
  - `Cech.cechH1BaseChange`: for `X/S`, `S`, `T` affine, `U`, `V`, `U ∩ V` affine,
    `Ȟ¹(U_T, V_T; 𝒪_{X_T}) ≅ Γ(T) ⊗_{Γ(S)} Ȟ¹(U, V; 𝒪_X)` (`TwoCech.H1BaseChangeEquiv`);
  - `finrank_cechH1FF`: for disjoint nonempty finite sets of places `s`, `s'`,
    `dim R_{UV}/(R_U + R_V) = g + ℓ(0) - 1` (Riemann–Roch);
  - `finrank_cechH1_eq_curveGenus`: **for every cover of a curve by two affine opens,
    `dim_k Ȟ¹(U, V; 𝒪_X) = curveGenus k X`** (closes CJ4b).
  Open (JAC2 part 2): Čech complex of a line bundle `L` on `X_T` (not pulled back from `X`) as a
  perfect two-term complex over `Γ(T)` (Stacks 0B91 for curves), `Rf_{T*}L` and base change.

Literature looked up: Stacks Project Tags 031P, 031Q, 031R, 031S, 031T, 0567 (2026-10-16);
056Q (Lemma 31.19.1), 0B9U (Lemma 44.6.1), 0B9N (Lemma 44.4.3), 02KH (Lemma 30.5.2)
(2026-10-17).
[LocAn] cites Serre's criterion as "[Mats], Chapter 7, §17.I, Theorem 39" (Lemma 13.3); Matsumura
is not available locally.

### MR7 — [LocAn] relative Grothendieck conjecture (`CurvesJacobian/LocAn/`, plan `iut-scratch/multiradial/MR7-plan.md`)

Target: belyi's `Belyi.Anabelian.RelIsomDGC` = `RelIsomDGC.Exists ∧ RelIsomDGC.Unique`
(`relIsomDGC_iff_exists_and_unique`, belyi 7206d78). First goal: the uniqueness half for affine
hyperbolic curves (the only curves MR8 uses), so that MR8 keeps only `RelIsomDGC.Exists` as a
hypothesis. Route (MR7 plan, "S2 route"): an automorphism `h` of `U` with Δ-inner `π₁ᵉᵗ(h)` fixes
the cusps; its lift to the maximal cover unramified over `U` centralises `Δ`; function-field
lemmas below then force `h = id`.

- (F1, done) `LocAn/PlaceAut.lean`: derivative `derivAt σ P` of an automorphism at a fixed place,
  multiplicative; finite order + derivative `1` ⇒ identity (`eq_one_of_fixes_of_derivAt_eq_one`);
  commuting finite-order automorphisms with equal derivative are equal (`eq_of_derivAt_eq`).
- (F2, done) `LocAn/FixedPlaceOrder.lean`: an automorphism fixing a place of a curve of genus
  `≥ 1` has finite order (`exists_pow_eq_one_of_fixes`; eigenvector on `L((g+1)P)` modulo
  constants, ramification moved by `σ`, `genus_belyi`).
- (F3/F4, done) `LocAn/Stabilizer.lean`: genus `0`, three fixed places ⇒ identity
  (`eq_one_of_genus_eq_zero`); an automorphism of order dividing `e` commuting with an automorphism
  of order `e`, both fixing a place, is a power of it (`exists_eq_pow_of_commute`).
- (G1, done) `LocAn/UniqueReduction.lean`: `InnerRigid` (a K-automorphism of `Spec Γ(U)` inducing an
  inner automorphism of `Π_U` is the identity) ⇒ uniqueness (`eq_of_isConjInduced_of_innerRigid`).
- (G2–G3, done) π₁ glue for `InnerRigid`: `LocAn/InnerRigidGalois.lean` (cusps fixed,
  centralising lift, fixed place above a cusp; `eq_of_chartHom_conj`) and
  `LocAn/InnerRigidAffine.lean` (**`innerRigid`**, for slim `G_K`: number fields and finite
  extensions of `ℚ_p`, `isSlimGk_padic`). Proper curves: `LocAn/UniqueProperNF.lean`,
  `LocAn/UniqueProperMLF.lean`.
- (Uniqueness half, done) `LocAn/UniqueNF.lean`: **`relIsomDGC_unique_numberField`**,
  **`relIsomDGC_unique_padic`** (`RelIsomDGC.Unique`, unconditional).
- (Thm C profinite, done) `LocAn/ThmC.lean`, `LocAn/ThmCMLF.lean`: points are determined by their
  sections for curves of geometric genus `≠ 0` over finite extensions of `ℚ_p` (`*_padic`), number
  fields (`*_numberField`) and subfields of finite extensions of `ℚ_p` (`*_of_padicExt`), with no
  Kummer-faithfulness hypothesis (MR5's `jacDivFree_padic`, `jacDivFree_numberField`,
  `jacDivFree_of_padicExt`). Open: subfields of finitely generated extensions of `ℚ_p` ([LocAn]
  Def. 15.4(i)).
- (S8 skeleton) `LocAn/ExistsAssembly.lean`: **`relIsomDGC_exists_mlf`**,
  **`relIsomDGC_exists_numberField`** derive the existence half `RelIsomDGC.Exists` (MR8's
  `hDGC`) from three explicit theorem arguments. These are the open MR7 debts:
  1. **`ExistsProperMLF p`** (S4–S7, T6/T7): existence for *proper* hyperbolic curves over every
     finite extension of `ℚ_p` ([TopSurr] Thm 4.12, [LocAn] §§7–14);
  2. **`AffineReduction p`** (S8/T8 + glue G): over finite extensions of `ℚ_p`, the proper case
     implies the general case (cusp preservation, filling cusps, cover argument before [LocAn]
     Thm 14.1);
  3. **`DescentNF p`** (S1, [LocAn] Cor. 15.5): existence over a finite extension `L ⊇ K` of `ℚ_p`
     implies existence over the number field `K`.

### MR3 — [AbsTopI] Lemma 4.5 (v), cusp preservation (`CurvesJacobian/CuspChar/`, plan `iut-scratch/multiradial/MR3-plan.md`)

Group-theoretic route (no hDGC). Step G (done): `CuspChar.mem_iff_map_mem_of_numCusp` — a
numerically cuspidal `Φ : Δ ≃ₜ* Δ'` (equal cusp counts `r(H) = r'(Φ H)` for all open `H`) maps
the cusp groups exactly onto the cusp groups, for any `IsCuspSet` (conjugation-stable,
self-normalising, procyclic with generator not a `p`-th power, containing the centralisers of their nontrivial elements,
finitely many cusps / `ℤ/p`-characters on open subgroups). Replaces [CombGC] Thm 1.6 (i), whose
"purely totally ramified cyclic covers" do not exist: G1 cusp count of `ℤ/p`-covers
(`cuspCount_ker_add`), G2 hyperplane counting (`card_mem_span_eq`, `transport_sameLine`), G3
Lemma T + compactness (`exists_mem_sup_of_numCusp`, `exists_map_le_of_numCusp`).
Step B (done up to one debt): `CuspChar.isNumCusp_of_cuspWeightIdentity` (ratio argument
`eq_of_mul_eq_mul`, character determinants `charDet`), cyclotomic character without finite
exponent on open subgroups (`arithCycChar_noExponent`, `l` odd), centraliser property of cuspidal
inertia in `Π̂_{g,r}` (`mem_inertia_of_commute`), `IsCuspSet (deltaCusps …)`, ℤ/2-character count
and covers with large ramification (`CuspChar/Delta.lean`). **Main theorem**
`CuspChar.mem_arithCusps_iff_map_mem` / `CuspChar.arithmeticExtIso` ([AbsTopI] Lemma 4.5 (v) over
number fields). Debt (explicit arguments `hW`, `hW'`): `CuspWeightIdentity` at `l = 3`, i.e.
`det(x | Hom(H, ℤ/3^k))² = χ(x)^{[Δ:H](2g-2+r) + r_H}` on an open subgroup (Kummer theory of the
covers, Weil pairing, Riemann–Hurwitz).

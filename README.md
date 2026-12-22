# curves-jacobian

Lean 4 / Mathlib algebraic geometry of curves needed by Mochizuki's relative p-adic
Grothendieck conjecture ([LocAn] = *The Local Pro-p Anabelian Geometry of Curves*) and by the
weights track (Weil RH, ℓ-adic weights) of the formalisation of the multiradial algorithm
(IUT III, Thm 3.11).

Scope (see `Blueprint.md` for the milestone list CJ0–CJ11): commutative algebra (Serre's
normality criterion, depth), smooth proper curves as schemes, comparison with function fields,
Picard schemes, Jacobians, theta divisors, étale cohomology of curves (Kummer sequence),
stable models, Néron models.

**Not here**: function fields, places, divisors, Riemann–Roch, zeta functions over perfect fields
— these live in `lana-agents/weil-curves` and will be a pinned lake dependency.

Toolchain `leanprover/lean4:v4.32.0`, Mathlib `v4.32.0` (commit 81a5d25), the same pin as `iut`.
No `sorry`, no `axiom`; CI builds with `--wfail`.

## Status

See `Blueprint.md`.

### For agents: fast local builds

`lake exe cache get` only covers Mathlib; compiling the other dependencies from source takes
hours. After every successful build of `main`, CI publishes the remaining build outputs (curves-jacobian
and its non-Mathlib dependencies) as the public release `lake-cache-<key>`, where the key
hashes `lake-manifest.json` and `lean-toolchain`. Instead of `lake exe cache get`, run

```bash
scripts/fetch-lake-cache.sh
```

It runs `lake exe cache get`, downloads and extracts the matching release with `curl` (no
token; a few GB, a few minutes; needs `xz`), and then reports, via `lake build --no-build`, the modules
that are not up to date: normally only the modules changed on the current branch, which
`lake build` then rebuilds. Rerunning it is cheap (an extracted cache is not
downloaded again). If the branch changed `lake-manifest.json` or `lean-toolchain`, the newest
release is used with a warning, and dependencies at other revisions are rebuilt. See the
comment at the top of the script for options.

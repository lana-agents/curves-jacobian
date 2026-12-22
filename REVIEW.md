Independent review of lana-agents/curves-jacobian PR #4 at 91ffd1848e7d90fb37f3fdce738b8db57f93a560

Scope: `git diff upstream/main...91ffd18` (the fork's `origin/main` is stale; the PR's real base is fead165). 7 files: workflow, 5 scripts, README. No `.lean` file, `lakefile.toml`, `lake-manifest.json` or `lean-toolchain` is touched, so there is no sorry/axiom/statement question.

## Findings
1. Trust and shells: n/a. No Lean changes, and no sorry, axiom or native_decide added.
2. Port fidelity: I diffed all four lake-cache scripts and the workflow against iut@82f5ee4. The only differences are the repo name/default (`lana-agents/curves-jacobian`), the root library (`CurvesJacobian`, passed to `check_root_imports.sh`) and the removal of iut's `Comparator/` own-module special case. The key formula is identical (`cat lake-manifest.json lean-toolchain | sha256sum | cut -c1-12`).
3. Packing vs this repo's manifest: the manifest has 18 packages. The 9 non-Mathlib ones are pi1, continuous-kummer-theory, belyi, weil-curves, formal-schemes, local-class-field-theory, elliptic-curves, oka and heights. They are packed, and the `«»` guillemets are stripped for directory names. mathlib and its 8 dependencies (plausible, LeanSearchClient, importGraph, proofwidgets, aesop, Qq, batteries, Cli) are excluded via mathlib's own manifest. `.trace` and `.hash` files are included because the whole `.lake/build` is archived. Parts are split at 1900M, below 2 GiB.
   - Risk: pack exits 1 if a package has no `.lake/build`. That could happen for a required package that nothing imports (oka or heights, say). It is fail-fast and publish-only, and cannot be checked before merge (see below).
4. Default branch: `main` is correct (checked with gh). The save and publish conditions use `refs/heads/main`.
5. Security: the top-level permission stays `contents: read`. Only `lake-cache-publish` has `contents: write`, and it runs only on push or workflow_dispatch on main. All actions are pinned by full SHA, identical to iut's (checkout v7.0.1, cache v6.1.0, lean-action v1.7.1). No `github.event.*` untrusted text reaches a shell. The only expression use is `${{ steps.cache.outputs.cache-matched-key }}` inside an echo, which is safe. The PR jobs only restore the cache, never save it, so a PR cannot poison main's cache. `GH_TOKEN` is passed only to the dry-run and publish steps.
6. Existing CI behaviour:
   - Preserved: `push` on all branches, `pull_request` and `workflow_dispatch` triggers; `lake build --wfail`; the `.lake` Actions cache, now explicit restore and save (saved on main only, as in iut).
   - Differences: lean-action v1 became a pinned v1.7.1 and checkout v5 became v7.0.1. A weekly cron (Monday 04:23) and a concurrency group with `cancel-in-progress: false` are added. The build step has `timeout 300m` and a 350 min job limit.
   - Not applied here: iut restricted `push` to `branches: [main]`. This PR keeps push on every branch, but only main saves cache entries, so there is no eviction risk. This is fine, but it does mean branch pushes plus the PR run build twice.
7. Release cleanup: publish keeps the current key and the 2 newest other `lake-cache-*` releases (`--cleanup-tag` on delete). Stale assets of the same tag are removed. The manifest is uploaded last, so a reader never sees a half-uploaded release.
8. CI on head 91ffd18: all green. The jobs build, import-order, changes and lake-cache-dry-run succeeded. lake-cache-verify succeeded. lake-cache-publish was skipped, as intended on a PR.
   - Caveat: the dry-run only printed "main has no build cache ... skipping the dry run", and verify found no release and exited 0 ("nothing to verify"). So pack, publish and fetch were NOT exercised on this repo in CI.
9. PR description: accurate ("No Lean code changed. Not built locally; relying on CI"). It should add the post-merge caveat below.

## Can only be verified after merge
- The first push to main builds cold (no main cache yet). It must finish within the 300 min `timeout`, and the PR build did complete, so it should. If it hits the timeout, the next run continues from the saved cache.
- `lake-cache-publish` (pack of all 9 packages, upload, release `lake-cache-<key>`), then `lake-cache-verify` with `--strict` on a fresh runner. Check that the release exists, that its assets are under 2 GiB each, and that `scripts/fetch-lake-cache.sh` works from a clean checkout.
- A subsequent PR touching `.github/workflows` or `scripts/` runs a real dry-run against main's cache.
- `.orchestra/validation.sh` was not changed. If it should call `scripts/check_root_imports.sh`, that is optional.

## Summary for the manager (suggested PR description)
Ports iut's downloadable lake build cache (iut PR #41) to this repository.
- The `build` job now restores and saves `.lake` through explicit `actions/cache` steps (saved only on main). It still runs `lake build --wfail` on all pushes and PRs. New jobs: `import-order`, `changes`, `lake-cache-dry-run`, `lake-cache-verify` and `lake-cache-publish`. Only `lake-cache-publish` has `contents: write`, and only on main. A weekly scheduled run keeps main's cache warm. Actions are pinned by SHA, identical to iut.
- `scripts/lake-cache-{key,pack,publish}.sh` and `scripts/fetch-lake-cache.sh` are copies of iut's. Only the repo name and root library differ. The key is the first 12 hex of sha256(lake-manifest.json + lean-toolchain). The packed set is `.lake/build` of this repo plus the 9 non-Mathlib packages, excluding mathlib and its dependencies. Release assets are split below 2 GiB, and only the 2 newest other `lake-cache-*` releases are kept.
- `scripts/check_root_imports.sh` runs `lake exe mk_all --lib CurvesJacobian --git --check`. The README gets a "For agents: fast local builds" section.
- No Lean code changed. CI on the PR is green. Pack, publish and fetch run only after merge (the PR dry-run skipped because main has no cache yet), so verify the first main run's `lake-cache-publish` and `lake-cache-verify` jobs.

VERDICT: APPROVE 91ffd1848e7d90fb37f3fdce738b8db57f93a560

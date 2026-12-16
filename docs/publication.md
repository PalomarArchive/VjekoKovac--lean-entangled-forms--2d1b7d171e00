# Publishing this revision

The bundle contains a complete Git history with branch `main`. The intended name here is `VjekoKovac/lean-entangled-forms`. The alternate spelling in the original link used an underscore before `forms`. Confirm the spelling in the repository URL before pushing. No external repository was modified by the local checks.

For an empty GitHub repository or one containing the parent commit and a local authenticated Git installation, run the following in the directory containing the bundle.

```bash
git clone -b main lean-entangled-forms-v2.bundle lean-entangled-forms
cd lean-entangled-forms
git rev-parse HEAD
git remote set-url origin https://github.com/VjekoKovac/lean-entangled-forms.git
git push -u origin main
```

Compare the displayed commit with the identifier supplied with the bundle. A push of the existing branch preserves that commit. Re-uploading files from a ZIP creates a different commit. The workflow is already tracked in the root commit and listens to every push. The command above does not force an update if the remote has unrelated history.

Open the repository's **Actions** tab and check **Lean build** on the exact commit. The job uploads build, axiom and comparison logs. If a hosted run passes, the twelve declarations in `comparator.json` are the proposed scope for a partial submission. The registry metadata describes exactly these twelve. The full Theorems 1 and 2 require additional proofs before they can be registered as unconditional results. An external release should also confirm the chosen Apache-2.0 code license and attribution.

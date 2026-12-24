# Contributing

Bug reports, questions and pull requests are welcome.

**The most useful report is a difference from the VM** that isn't one of the
[known ones](docs/model.md#known-differences-from-the-vm), with the smallest contract and call that show it:

- The model refuses a contract, or has no answer (`stuck`), where the VM works: open an issue.
- The model gives a different answer than the VM: this could make a proof wrong, so report it privately, as
  [SECURITY.md](SECURITY.md) explains.

## Pull requests

- For a larger change, open an issue first, so that we can agree on the approach.
- Run `scripts/check.sh`. If you change the model, the parser or the loader, also run `scripts/compare.sh`.
  [Development](docs/development.md) explains both.
- A new or changed built-in needs calls in `harness/` that compare it with the VM.
- Proofs may use only Lean's three standard axioms, and no `sorry`.

Contributions are licensed under [Apache 2.0](LICENSE), like the rest of the project.

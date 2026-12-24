# Contributing

Bug reports, questions and pull requests are welcome.

**The most useful report is a difference from the VM:** a contract that the model runs differently from Stacks, or refuses although
the VM accepts it. Please check the [known differences](docs/model.md#known-differences-from-the-vm) first, then open an issue with
the smallest contract and call that show it. If it could make a proof wrong, see [SECURITY.md](SECURITY.md) instead.

## Pull requests

- For a larger change, open an issue first, so that we can agree on the approach.
- Run `scripts/check.sh`. If you change the model, the parser or the loader, also run `scripts/compare.sh`.
  [Development](docs/development.md) explains both.
- A new or changed built-in needs calls in `harness/` that compare it with the VM.
- Proofs may use only Lean's three standard axioms, and no `sorry`.

Contributions are licensed under [Apache 2.0](LICENSE), like the rest of the project.

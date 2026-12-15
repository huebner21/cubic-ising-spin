# Attribution for the fixed-total comparison

[StrictIsing/Huang.lean](../../StrictIsing/Huang.lean) is adapted from Tzu Chen Huang's [ising-fourth-cumulant](https://github.com/tzu-chen/ising-fourth-cumulant/tree/25d4b98ded2f2e8093a53fb0a7ac6d5cbd1ff416/lean/HigherVoa/Ising) at commit `25d4b98ded2f2e8093a53fb0a7ac6d5cbd1ff416`. The [Apache License 2.0](LICENSE) is copied from that revision. See the [original proof guide](https://github.com/tzu-chen/ising-fourth-cumulant/blob/25d4b98ded2f2e8093a53fb0a7ac6d5cbd1ff416/lean/README.md) for Huang's scope and notation.

The adapted file combines the modules `Basic`, `Switching`, `Connectivity`, `Meeting`, `Colourings`, `Walsh`, `FourColours` and `Transport` in the original `HigherVoa.Ising` namespace. The source header records that it has been modified. The port replaces module visibility directives with ordinary sections and imports, adjusts declarations and proofs to Lean 4.29.0 and the pinned Mathlib API, and expands the parity disjunction where needed. It retains kernel evaluation of the finite identities. The upstream project targets Lean 4.35.0.

The independent additions in `StrictIsing.Words` construct the common weighted sums from the Hamiltonian, implement the component exposure and two-visit argument, and connect them to this project's infinite-volume result. No endorsement by the upstream author is implied.

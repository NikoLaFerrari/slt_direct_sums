## Formal proof in Lean

[The checked theorem](lean/Spectrum.lean) covers the entire interval, the maximum for every pair of positive finite marginal dimensions and the special case **M(3,3) = 8**. The [definitions](lean/Dimension.lean) allow arbitrary domains and label types and require a finite nonempty set of participating rows. The [guide](lean/README.md) explains the indexing convention and two small variations in the construction.

The [script](lean/check.sh) compiles the sources in a fresh directory, exports the theorem with its dependencies and replays it in leanchecker. This uses only Lean 3.51.1 and its core library. The exported proof checked 1,113 declarations and used only the three standard axioms of propositional extensionality, quotient soundness and classical choice.

~~~sh
bash lean/check.sh /path/to/lean-3.51.1-linux/bin
~~~



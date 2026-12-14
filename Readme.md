# ReverseCircuit

## 💡 What is ReverseCircuit?

ReverseCircuit studies how much of an unknown finite circuit can be recovered from partial observations. A problem starts with a set of candidate truth tables and an allowed observation protocol. The project records which candidates remain compatible, when a property is identifiable, and how many additional questions a strategy needs in the worst case.

The notation `?` marks an unknown operation. `⊕` is reserved for the already-defined exclusive-or operation.

## 🚀 Getting started

The repository is split into three independently checkable language projects.

- [Lean definitions](projects/reverse-circuit.lean/reverse-circuit) hold formal statements and proofs.
- [Rust library](projects/reverse-circuit.rs) holds reusable data and execution boundaries.
- [TypeScript package](projects/reverse-circuit.ts) is the host-facing SDK and the only command entry.

From the TypeScript project, build the package and run its command with `reverse-circuit`.

## ✨ Highlights

- finite candidate sets and partial truth-table observations
- compatibility, distinguishability, identification, and construction
- fixed and adaptive question strategies
- separate accounting for observation cost, computation, and output size
- formal statements that can be checked independently of the host SDK

## 🧪 Examples

The first worked problem is the four-cell binary operation table. It compares construction of any compatible table, direct identification, and the impossibility of identification when the protocol only compares cells.

## 📜 License

ReverseCircuit is distributed under the [Mozilla Public License 2.0](License.md).

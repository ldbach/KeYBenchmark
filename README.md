# KeY Benchmark

## Overview

This repository contains the Java implementations, JML specifications, and KeY proofs used in a benchmark of formal verification of Java algorithms.

The benchmark investigates the degree of automation achievable when verifying different algorithms with KeY, focusing on proof results, complexity, and the need for manual proof interactions.

## Algorithm Categories

The benchmark covers algorithms from the following categories:

- Sorting
- Searching
- String Matching (Rabin–Karp)
- Graph Algorithms
- Greedy Algorithms

## Verification

Each algorithm is implemented in Java and annotated with JML specifications. The specifications are verified using the KeY theorem prover.

The verification results are evaluated using the following metrics:

- Verification result
- Number of manual interactions
- Proof tree nodes and branches
- Symbolic execution steps
- Verification time

## KeY Tool

The KeY tool can be obtained from the [official KeY website](https://www.key-project.org/).
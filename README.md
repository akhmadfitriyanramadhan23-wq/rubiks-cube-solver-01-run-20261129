# Rubik's Cube Solver

A Rubik's Cube solver for make.fun's "Build the best Rubik's Cube solver,
29 November 2026" bounty. One program answers all ten instances of a set
in a single run.

## How it works

Herbert Kociemba's two-phase algorithm, written from the algorithm's
published description, with every table built at run time from the cube's
own move definitions:

- **Phase 1** reduces the scrambled cube to the subgroup H (corners and
  edges oriented, the four middle-slice edges in the slice).
- **Phase 2** solves inside H, where only quarter turns of U and D and
  half turns of the other faces are allowed.

Both phases search with iterative deepening, pruned by exact
breadth-first distances in small coordinate pairs (slice+twist,
flip+slice, corners+slice+parity, edges+slice+parity). A quick pass finds
a solution of at most 22 moves; an improvement pass then spends the node
budget looking for shorter ones. Every limit is a node count, never a
clock reading, so two runs answer byte for byte alike.

## Running it

```sh
mkdir -p out
MAKEFUN_INPUT_DIR=practice/input MAKEFUN_OUTPUT_DIR=out node main.ts
```

It reads `/input/<id>/cube.txt` (Kociemba facelet order U, R, F, D, L, B)
and writes `/output/<id>/solution.txt` for each instance — moves
separated by spaces, each a face letter with `2` for a half turn or `'`
for a counter-clockwise quarter turn.

## Practice result

On the kit's practice set the solver scores about 6,800 of 10,000
(house baseline: about 5,650), with solutions of 16–20 moves against
pars of 14–16. It runs the set in about 33 seconds on one CPU, inside
the 60-second wall budget.

## License

MIT. See LICENSE.

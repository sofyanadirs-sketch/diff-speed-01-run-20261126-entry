# Diff two texts faster — makefun-diff drop-in

[![make.fun · diff-speed-01-run-20261126](https://make.fun/badge/diff-speed-01-run-20261126.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![rank](https://make.fun/badge/diff-speed-01-run-20261126/sofyanadirs-sketch/diff-speed-01-run-20261126-entry/rank.svg)](https://make.fun/bounty/diff-speed-01-run-20261126/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)
[![reward](https://make.fun/badge/diff-speed-01-run-20261126/sofyanadirs-sketch/diff-speed-01-run-20261126-entry/reward.svg)](https://make.fun/bounty/diff-speed-01-run-20261126?utm_source=github&utm_medium=readme&utm_campaign=diff-speed-01-run-20261126)

A from-scratch, dependency-free ES module (`solve.js`) whose `run(input)`
returns exactly the patch makefun-diff 1.0.0 returns for every
`{ old, new }`, faster.

Approach: lines are interned once per case to small integer ids (one extra
bit for whether the line ends in `\n`), then Myers's greedy search runs on
integer ids with its V table in one flat `Int32Array` — no object is
allocated inside the search — using the reference's exact candidate rules
(no move past either text's end, no edge-diagonal pruning, deletion wins
a tie) and its exact patch layout (3 kept lines of context, hunks merged
at most 6 kept lines apart). The script is recovered by walking the stored
V rows back from the end, replaying the same rules and tie-break.

`main.ts` is the house driver from the kit, unchanged. Nothing is cached
from one case to the next; the output is a pure function of the input.

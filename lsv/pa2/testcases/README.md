# PA2 grading test cases

`cases.csv` lists the 15 graded cases. Each case runs
`read <benchmark>; strash; lsv_kl_flex <k> <l>` once.

To check your own output, run the command for a case and compare its result lines with `golden/<case>.txt`. Line order does not matter.

## Scoring (max 100 + 30 bonus)

| Item | Points |
|---|---|
| Builds (Linux, g++) | 40 |
| `lsv_kl_flex` is defined | 40 |
| Regular cases R01–R26 | 10 × 2 = 20 |
| Bonus cases B1–B5 | 4 + 5 + 6 + 7 + 8 = 30 |

- **No PA2 submission:** a branch whose `src/ext-lsv` is unchanged since PA1 grading gets 0.
- **Misspelt command name** (e.g. spaces instead of underscores): the command points and all test points are halved, as in PA1.
- **Missing standard `#include`:** if the first build fails, it is retried once with the standard headers force-included (`g++ -include bits/stdc++.h`). This is because macOS includes them implicitly. There is no deduction.
- **Limits per case:** 600 s wall time and 32 GB memory, on a dedicated physical core of the grading workstation (AMD Threadripper PRO 7965WX).

## Checking

- The output lines `V: U: F_0 ... F_{2^n-1}` are compared with `golden/<case>.txt` as a multiset, so line order does not matter.
- Whitespace, hex letter case and leading zeros are normalised before comparing.
- Any other output (prints, timing) is ignored.

## Benchmarks

- `example`, `adder`, `int2float`, `mem_ctrl`, `router`, `square` and `square_o10/12/16` are the PA1/PA2 benchmarks.
- `square_o48/64/80` are cones of `square` (`cone -O 0 -R <r>`), built the same way as `square_o10/12/16`.

## Golden outputs

- **Regular cases, B1, B2:** a naive reference implementation and an independent efficient implementation produce identical output.
- **B3, B4:** two SAT back ends of the efficient implementation agree.
- **B5:** the efficient implementation's output is matched exactly by 12 independently written submissions.

## Grading statistics (44 submissions with `lsv_kl_flex`)

| Case | Passed | Slowest passing run (s) | TA efficient implementation (s) |
|---|---|---|---|
| R01–R26 | 42 pass all 10 | 62 (R20) | < 0.4 |
| B1 | 36 | 358 | 2 |
| B2 | 33 | 403 | 6 |
| B3 | 28 | 373 | 189 |
| B4 | 29 | 564 | 51 |
| B5 | 12 | 388 | 435 |

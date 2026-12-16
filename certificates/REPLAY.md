# Replaying the certified computations

This folder contains the programs, inputs, run scripts and logs of the six certified computations of Part III of the
paper: the itinerary of the unstable manifold (`itinerary/`), Computation D (`d_statement/`), and the centre curve with
Computations (A1)-(A4) (`h0/`). It does not contain Tucker's data file `ResultFile`; `fetch_tucker.sh` obtains it.

All commands below are run from this folder (`certificates/`), after `bash fetch_tucker.sh` (Section 2). Every run
script writes into a directory `out/` next to it (`itinerary/out/`, `d_statement/out/`, `h0/out/`) and builds into
`build/`; `logs/` holds the logs of record and is never written by the scripts. Every program exits with status 0 when
it reports `CERTIFIED` and 1 otherwise; every run script exits with 0 if and only if its checks are certified and its
controls fail where they are expected to. A replay is compared with the record by its decisive lines (the verdict lines
and the numbers in them).

## 1. Dependencies

Versions used for the runs of record (other recent versions are expected to work, but were not tried):

| component | version | how to obtain |
|---|---|---|
| GCC (`g++`, `gcc`) | 16.2.1 20260810 | system compiler; C++17 |
| CMake (to build CAPD) | 4.5.0 | system package |
| CAPD (CAPD::DynSys) | 6.1.0, commit `731079217a9254ea2948d742df2b170895effe7f` | https://github.com/CAPDGroup/CAPD |
| filib++ | 3.0, as bundled with CAPD (`capdExt/filibsrc`) | built with CAPD |
| FLINT (with Arb) | 3.6.0 | https://flintlib.org, or the system package |
| MPFR | 4.2.2 | system package |
| GMP | 6.3.0 | system package |
| Python | 3.14.10 | |
| mpmath | 1.4.1 | `pip install mpmath==1.4.1` |
| SymPy | 1.14.0 | `pip install sympy==1.14.0` |
| coreutils `sha256sum`, `curl`, `gzip` | any | |

The scripts run Python as `python3 -I` (isolated mode: the user site directory and `PYTHON*` variables are ignored), so
mpmath and SymPy must be installed for that interpreter. A virtual environment is the simplest way to get exactly these
versions:

    python3 -m venv venv && venv/bin/pip install mpmath==1.4.1 sympy==1.14.0
    export PATH="$PWD/venv/bin:$PATH"     # then run the scripts as below

Each run script prints the Python, mpmath and SymPy versions it imported (the (A2) scripts print the compiler version
only).

CAPD was configured with

    cmake -S CAPD -B CAPD/build -DCMAKE_BUILD_TYPE=Release -DCAPD_INTERVAL_TYPE=FILIB \
          -DCAPD_ENABLE_MULTIPRECISION=OFF -DCAPD_BUILD_ALL=OFF -DCAPD_BUILD_EXAMPLES=OFF -DCAPD_BUILD_TESTS=OFF \
          -DCMAKE_INSTALL_PREFIX="$CAPD_PREFIX"
    cmake --build CAPD/build -j && cmake --install CAPD/build

The scripts look for `$CAPD_PREFIX/include` and `$CAPD_PREFIX/lib` (`libcapd.a`, `libfilib.a`); `CAPD_PREFIX`
defaults to `$HOME/.local`. Every C++ program is compiled with

    g++ -std=c++17 -O2 -frounding-math -D__USE_FILIB__ -DFILIB_EXTENDED -DFILIB_HAVE_SSE ... -lcapd -lfilib

The Arb engine is compiled with `gcc -O2 ... -lflint -lmpfr -lgmp -lm`; FLINT must be on the default include and
library path.

## 2. Tucker's data

`ResultFile` accompanies W. Tucker, *A rigorous ODE solver and Smale's 14th problem*, Found. Comput. Math. 2 (2002)
53-117. It is not redistributed here.

    bash fetch_tucker.sh                  # downloads it into tucker_data/ResultFile and checks the hash
    bash fetch_tucker.sh /path/to/copy    # or: checks and copies a copy you already have

| file | source | SHA-256 | size |
|---|---|---|---|
| `ResultFile` | https://pi.math.cornell.edu/~warwick/main/rodes/ResultFile | `1761265eb566d74cf1118af426538d57c5389011ca73b635f956d13ceea50046` | 1117886 bytes, 7259 lines |

Every program that reads `ResultFile` checks this hash first. Tucker's program sources are not needed to replay
anything here. For reference: the archive `programs.tar` linked from https://pi.math.cornell.edu/~warwick/main/rodes.html
had SHA-256 `bb172e78fd72e12c6d0244cb143e16cff406c39604ca9b04f2c148b23d606d89`, and
https://pi.math.cornell.edu/~warwick/main/rodes/validate.cc had SHA-256
`d7398241121f6ff7e87483c96c1dbe554df4ce2d800e914cbbec14bd12206d96`; their reading of the columns of `ResultFile` is
the one stated in Part III, Section "Tucker's data".

## 3. The logs of record

Every log in `*/logs/` except the six (A2) logs `h0/logs/a2_*.log` was produced by the programs and run scripts of this
folder exactly as published, run from a copy of it as in Section 4, and is copied unchanged from that run's `out/`
directory (`<dir>/out/X` is `<dir>/logs/X`). The source hashes at the top of these logs are those of the published
files (Appendix A.4).

The (A2) logs (bulk, window and wedge containment) were produced by versions of the programs that compute the same
things and differ from the published ones only as follows:

- in `h0/a2cert/`: the licence header and comments; file paths (`certify_itinerary/` for `itinerary/`, the output
  directory `logs/` for `out/`, and `$HOME/.local` for `${CAPD_PREFIX:-$HOME/.local}`); `run_a2_wedge_desc.sh` lacks
  the three lines that build `a2_c0map` (`a2_wedge_desc.log` was produced with the binary built by
  `run_a2_window.sh`); and, for `a2_window_main.log`, `a2_window_alt.log` and `a2_wedge_desc.log`, `a2_window.py` and
  `run_a2_window.sh` lack the option of reading t^- from `itinerary/logs/capd_alt.log`, whose default is the behaviour
  used there (`a2_window_alt_talt.log` uses the option);
- in the modules they import (`d_statement/tucker_cone.py`, `h0/centre_curve.py`, `h0/nr_cells.py`,
  `h0/a1_cert.py`): the licence header, comments, file paths, functions that no published program calls, and checks
  written as `assert` where the published modules print `NOT CERTIFIED` and exit with 1 (none of these checks fails in
  those runs).

Appendix B gives, for each file whose SHA-256 is printed in these logs, that hash and the hash of the published file.
In these six logs the following replacements were made, line by line and in this order; every other byte is as the
programs wrote it:

1. the absolute path of the directory containing the program directories, followed by `/`, by `./`; then
   `certify_itinerary/tucker_data/` by `tucker_data/`; then `certify_itinerary/` by `itinerary/`;
2. `host <name>` by `host HOST` and `date <ISO 8601 time>` by `date DATE`.

The (A2) programs read `itinerary/logs/capd_main.log` and `capd_alt.log`; the published files are byte-identical to
the ones they read, so the hashes of them printed in the (A2) logs match.

## 4. The computations

Times are those printed at the end of the logs (`elapsed`, or `total` for (A2)): wall-clock on one core of a machine
shared with other computations, so they may vary by a factor of two. Memory is the maximum resident set size of the
whole script, the compiler included, measured for the replay of Section 5.

### 4.1 Itinerary (`itinerary/`)

    bash itinerary/run_engine.sh capd       # CAPD, order 20, C0Rect2Set
    bash itinerary/run_engine.sh capd_alt   # CAPD, order 30, C0HORect2Set
    bash itinerary/run_engine.sh arb        # independent Arb integrator
    bash itinerary/run_separation.sh
    bash itinerary/run_hits_in_N.sh         # reads the hit boxes from itinerary/logs/;
                                            # ENGINE_LOGDIR=itinerary/out uses your own engine runs instead
    bash itinerary/run_nr_disc.sh

Each `run_engine.sh` writes `itinerary/out/<run>.log` and a summary `itinerary/out/run_engine_<engine>.log` whose last
line must be `ALL AS EXPECTED`. Runs and controls (expected outcome):

| run (CAPD; Arb analogous) | expected |
|---|---|
| `capd_main` / `capd_alt` / `arb_main`: pattern `R L^25 R` | `CERTIFIED` |
| `*_ctrl_pattern`: pattern `R L^26` | `NOT CERTIFIED: first failure at hit 27 pattern` |
| `*_ctrl_mirror`: face u = -delta, pattern `L R^25 L` | `CERTIFIED` |
| `*_ctrl_homoclinic`: rho in [13.92655740, 13.92655742], section z = 20 | `NOT CERTIFIED`: CAPD `exception before all returns were computed`, Arb `set width blew up at t ~ 6.05469` |
| `*_cmp_below`, `*_cmp_above`: rho in [13.92650000, 13.92650002], [13.92660000, 13.92660002] | `CERTIFIED` (patterns `RR`, `RL`) |
| `capd_ctrl_block_etaz`, `capd_ctrl_block_etas`, `capd_ctrl_block_q` (`capd` only): eta_z = 1e-15, eta_s = 1e-6, q = 1/2 | `NOT CERTIFIED: block check failed` |

`run_separation.sh` must end `SEPARATION HOLDS (N = F u S(F) splits as N_R = N cap {y<x}, N_L = N cap {y>x} = S(N_R))`,
with `rectangles 7259 distinct 7259`, `in {y > x}: 1461  in {y < x}: 5798  meeting y = x: 0`, `rectangles whose
S-image is also listed: 0`, the sector line `smallest a = -1.50095856322656496, largest b = 53.3477159406298611 deg;
openings b - a in [5.0000000000002629, 14.78547068738927826] deg; all in (-45, 90) deg with a < b: True`, and the
control count 15. `run_hits_in_N.sh` must end `RESULT CERTIFIED`, with `all 27 hits in N: True` for the three engines
and `N in {xy < 72}: True (max of upper bounds of xy - 72 over cells: -16.0677)`. `run_nr_disc.sh` must end `RESULT
CERTIFIED`, with `N_R: components 1  vertices 8943  edges 16201  squares 7259  Euler characteristic 1  boundary edges
3366  pinch vertices 0` and the three controls `disc False`.

Time: 7-12 s per `run_engine.sh` (with the build), at most 3 s for each exact check. Memory: 330 MB for a CAPD script
(the build), 75 MB for the Arb script, at most 75 MB for the exact checks.

### 4.2 Computation D (`d_statement/`)

    bash fetch_tucker.sh                  # once, if tucker_data/ResultFile is not there yet
    bash d_statement/run_dcert.sh main
    bash d_statement/run_dcert.sh alt

Each builds `capd_dcert` and runs 30 stages and controls, with per-stage logs `d_statement/out/dcert_<engine>_*.log`;
the summary `d_statement/out/run_dcert_<engine>.log` must end `ALL AS EXPECTED`. Stages `a`, `b`, `chain9`, `chain10`,
`chain11`, `chaincheck`, `c9`, `c10`, `c11`, `cone`, `d9`, `d10`, `d11` end `CERTIFIED`; the controls end `NOT
CERTIFIED` with first failure at: `a_ctrl_shift` krawczyk; `a_ctrl_sides` itinerary box 0; `b_ctrl_a1` B not in N_R;
`b_ctrl_side` side of P(B); `b_ctrl_m5` cone condition; `b_ctrl_cover` covering E+; `chain_ctrl_side` and
`chaincheck_ctrl` step 1 side; `gl_ctrl` exception (Gamma_L); `c9_ctrl_alpha` D not in int N; `cone_ctrl_kappa0`
undetermined; `cone_ctrl_rot10` not in the interior; `d9_ctrl_H1e-3`, `d10_ctrl_H1e-3`, `d11_ctrl_H1e-3`,
`d_ctrl_h2beyond`, `d_ctrl_tplus` no chain crosses.

Decisive lines (main engine): stage `b` `pieces U of [-a, a]: 100, shared endpoints, cover [-a, a]: 1`, covering
`G(E+) u [-0.00021710641830480096, -0.00021708929171293081]`, `max |v| over G(B) pieces: 1.7455710807923343e-08`;
each chain stage `chain intervals: 600, shared endpoints, cover [s_lo, s_hi]: 1`; `chaincheck` `contiguous from s_lo
to s_hi of dcert_params.txt (j = ...): True` for j = 9, 10, 11; each `c` stage `grid 40 x 20 of D_j: shared endpoints,
covers D_j: 1` and `pieces Q: 8 x 4, shared endpoints, cover D_j: 1`; cone stage `pieces Q: 8 x 4 grid with shared
endpoints covering [-alpha, alpha] x [-H, H]: True`, worst angular margins 2.9280, 2.6556, 2.2347 deg for j = 9, 10,
11, `alpha - r_h - kappa (H + r_h)` 4.9999999589e-03, 4.9999999530e-03, 4.9999999455e-03; crossing stage `max |v|
there` 0.0033781031058539033, 0.0033193988980195115, 0.0032749603006680711 for j = 9, 10, 11.
Time: 370 s (main), 483 s (alt). Memory: 367 MB.

The chain files and the cone-stage files (`out/dcert_<engine>_chain*.txt.gz`, `out/dcert_<engine>_c*.json`) are not
published; their hashes are in Appendix A.3.

### 4.3 Computation (A1) (`h0/`)

    bash h0/run_a1.sh

Runs `h0/a1_cert.py`, which writes `h0/out/L_r.txt`, and checks that this file is byte-identical to `h0/L_r.txt`.
Expected (log `h0/logs/a1_cert.log`): `(A1): 7259 of 7259 cells pass; worst slope margin m_r >= 0.06883050 at cell
(-983, -93) ...`, `X̄_R ⊂ N_R certified on [x_a', x_b'] = [-87269/16384, 127673/16384] = [-5.326477, 7.792542]`, the
controls as in the log, `controls and checks: all as expected`, `exit 0`, two equal hashes
`d35df6abe7a63bdddd7af90018cb6c30d77def2124f1e1617bf2057fcc8eb5a7` and `out/L_r.txt identical to L_r.txt: yes`.
Time 23 s, memory 45 MB.

### 4.4 Computation (A2) (`h0/a2cert/`)

    bash h0/a2cert/run_a2_bulk.sh main 6      # 6 worker processes
    bash h0/a2cert/run_a2_bulk.sh alt 6
    bash h0/a2cert/run_a2_window.sh main 4
    bash h0/a2cert/run_a2_window.sh alt 4
    bash h0/a2cert/run_a2_window.sh alt 4 alt # t^- read from itinerary/logs/capd_alt.log
    bash h0/a2cert/run_a2_wedge_desc.sh

Logs `h0/out/a2_bulk_<engine>.log` (and `h0/out/a2_bulk_<engine>_pieces.txt.gz`), `h0/out/a2_window_<engine>.log`,
`h0/out/a2_window_alt_talt.log`, `h0/out/a2_wedge_desc.log`; records in `h0/logs/` (Section 3). Expected:

- bulk, main: `passed pieces: 19738`, `max L used 14.2141820174`, `control 10L: 300 of 19738 certified image boxes
  FAIL with 10 L`, `given up: 0 pieces`, `CERTIFIED`; alt: 19786 pieces, 302 control failures, `CERTIFIED`.
  Time 1260 s (main) and 1225 s (alt) wall-clock on 6 processes; memory not recorded.
- window, main: `columns: 2407 tested, 0 failed; max L used 2.4519345606224703`, `control 10 L_pb FAILS (as it must)
  at column s=28999/10000 k=-5297`, `CERTIFIED`; alt (both t^- sources): max L 2.8794520028335095, control fails at
  k=-5306, `CERTIFIED`. Time 688 s (main), 759 s (alt), 381 s (alt, t^- from `capd_alt.log`); memory 65 MB.
- wedge containment: on both sides `descending limit [-0.112500737, 0.102315424]; certified-run sigma [-0.112500737,
  0.102315424]; contained: True`, `RESULT: CONTAINED`, then the control `RESULT: NOT CONTAINED`, `ALL AS EXPECTED`.
  Time 39 s and 41 s for the two sides (plus the build of `a2_c0map`); memory 320 MB.

### 4.5 Computation (A3) (`h0/`)

    bash h0/run_a3.sh          # block, window, cover, faces, with controls; per-run logs in h0/out/a3/
    bash fetch_tucker.sh       # once, if tucker_data/ResultFile is not there yet (needed by the next line)
    bash h0/run_a3_inN.sh      # the same crossings tested for lying in N; logs in h0/out/a3_inN/

`run_a3.sh` prints one line per run and must end `ALL: AS EXPECTED` (record `h0/logs/a3/run_a3.log`): `block`,
`window_o20`, `window_o30`, `cover_curve_o20`, `cover_curve_o30`, `face_±1_o20`, `face_±1_o30` CERTIFIED;
`ctrl_sides` NOT CERTIFIED: sign at s_0; `ctrl_shift` NOT CERTIFIED: piece 0: CAPD: PoincareMap error;
`ctrl_adjacent` NOT CERTIFIED: piece 48: hit off the face; `cover_ctrl_window` NOT CERTIFIED: 42 pieces;
`face_ctrl_zero` NOT CERTIFIED: 8 boxes. Decisive numbers: window `pieces whose 400 time pieces (shared endpoints)
cover [0, t_hit]: 256 of 256` at both orders; cover `pieces 868 bad 0 return times in [0.55006772704244311, ...]`
(order 20) and `pieces 1104 bad 0 return times in [0.54893786884800533, ...]` (order 30), each after `exit status 0`;
faces `failed leaves 0`, max return time 0.95756442581696655 (order 20) and 0.96034847275203361 (order 30). Time
330 s, memory 335 MB.

`run_a3_inN.sh` must end `ALL: AS EXPECTED` (record `h0/logs/a3_inN/run_a3_inN.log`), with the lines `x3' > 0 on
{x3 = -1/4} in Q: RESULT: CERTIFIED`, `curve in N: RESULT: CERTIFIED`, `face 1 in N: CERTIFIED`, `face -1 in N:
CERTIFIED` and `control, whole face 1: NOT CERTIFIED: 22272 boxes`. Decisive numbers: curve `pieces 10809 bad 0` and
`returns not in N (counted as failures): 0` in the last run of `a3_cover`; each face `boxes tried 2560 failed leaves
0` and `returns not in N (counted as failures, before bisection): 0`; the control `boxes tried 32688 failed leaves
22272`, which are all 256 x 87 boxes of side 1/128 in the rows x3 in [-1, -41/128]. `a3_x3bound.log` gives the bound
of x3' on {x3 = -1/4} in Q, `>= [0.66597355772862...` over the whole face and `>= [0.66648382012352...` subdivided, and
the control at x3 = +1/4, `>= [-0.66684951320980...] (must be <= 0)`. Time 1076 s.

### 4.6 Computation (A4) (`h0/`)

    bash h0/run_a4.sh          # logs in h0/out/a4/

Must end `ALL AS EXPECTED` (record `h0/logs/a4/a4_run.log`): `(C) ... Gershgorin lower bound 4.57822 ok`,
`(G) ... >= 22.8255 ok`, `(N) 14518 cells of N: max V_L <= 233.253 (need < 1541) ok`, both controls of (C) failing,
and for each engine both faces `pieces 64, failed 0, max z over [0,T] 14.62... (need < 27), min V(T) 1651.19...
(need > 1541)`, `pieces whose 2000 time pieces (shared endpoints) cover [0, T]: 128 of 128`, `RESULT: CERTIFIED`, then
the control with z < 7 `failed 64 ... RESULT: NOT CERTIFIED`. Time 24 s, memory 310 MB.

## 5. Replays of this folder

Sections 4.1, 4.2 (both engines), 4.3, 4.5 and 4.6 were run from a copy of this folder exactly as published, with
`ResultFile` installed by `fetch_tucker.sh` from a local copy; their logs are the logs of record (Section 3).

The wedge containment and the main-engine window run of 4.4 were also run from this folder: their decisive lines are
identical to `h0/logs/a2_wedge_desc.log` and `h0/logs/a2_window_main.log` (the logs differ only in the source hashes of
Appendix B, the host and date lines, and the times). The (A2) bulk runs and the alternative-engine window runs were not
run from this folder as published; their logs are those described in Section 3.

## Appendix A. SHA-256 of the published files

### A.1 Input and data files

```
b5ef4d60853c887cb7255994b0d79b4294e0518f26beb1b52001e017be03edf1  h0/centre_curve.txt
d35df6abe7a63bdddd7af90018cb6c30d77def2124f1e1617bf2057fcc8eb5a7  h0/L_r.txt
024a28cd62ed1631c07ac080b99457a1d4dd711666e763019089c79979f30571  d_statement/dcert_params.txt
```

### A.2 Logs of record

```
f0dcb9db8b003953df1758637b1bbb580ef6a2eb8db66f181a291039fe39003c  d_statement/logs/dcert_alt_a.log
8ef7e84da067606c41855ac2abf5b5aaaedd9d089ba66cedff2241185ded638e  d_statement/logs/dcert_alt_a_ctrl_shift.log
6124b7f0342dc0087047e595fc4f3261c2e4342e515b8579b0fa52f26f651f7a  d_statement/logs/dcert_alt_a_ctrl_sides.log
8cb260c3bcaf5983dc8dc006f8bd4046e66de6810b22ce39da4d6a9b4d5e189e  d_statement/logs/dcert_alt_b.log
e24615833933f420f7d47d93e078f3a526a86adc87a367d9f7c5556277f12ab1  d_statement/logs/dcert_alt_b_ctrl_a1.log
6380ae68a6aa9c011d89a2ac2f553725a0ee25a241f743e57946e5d61e8df621  d_statement/logs/dcert_alt_b_ctrl_cover.log
238b20e1e192ce667729dd02ee50e951e2039c9c266aaac2d20aebfa3b98650a  d_statement/logs/dcert_alt_b_ctrl_m5.log
907f6d020dbc60c5e4dee236c11f1ce03678ee3c0edf1330460ff90457a18863  d_statement/logs/dcert_alt_b_ctrl_side.log
0856b3319fcd4a19227c72c845780a70b7fed3a84fa01d468b22c687967a9a54  d_statement/logs/dcert_alt_c10.log
c1bb77b5a5552bbaac080ee5dcf75ad1d72f0f00dcc255d7c65a777609e77e20  d_statement/logs/dcert_alt_c11.log
9eedf95bd34a7c27205dd5f881438ea237c2a5eed14ea42edba87d9bc6382995  d_statement/logs/dcert_alt_c9.log
af69a9544f35aa45308176a70cfd5f4bb33a9f1129f5eca805bd057ca16bebcb  d_statement/logs/dcert_alt_c9_ctrl_alpha.log
d04ee62d6c0fd50e56d8ad766ae798e1dfad83764b4bcbeaee93c470fabf2e56  d_statement/logs/dcert_alt_chain10.log
4603d71d9b47fda4668712523a16a90f1799e83897286d91c358c32788d0d451  d_statement/logs/dcert_alt_chain11.log
5536dcb72c870fe9c8ede76fcd98f811c1aee317732a972d80f3e6ca5dbc5d2a  d_statement/logs/dcert_alt_chain9.log
a725b5cf45035d3dd3300a7fb1b6474d11ca3f75106c3c638a6f0246f8bd1a4f  d_statement/logs/dcert_alt_chain_ctrl_side.log
8bda05ef85996be359315a92e77a498095037678f3130985197b2954a816f5a7  d_statement/logs/dcert_alt_chaincheck.log
a9bbb79ad819a480355d4538176ed75663366a8545e808c9aa44025e97ce36e6  d_statement/logs/dcert_alt_chaincheck_ctrl.log
c042061002579182a8f996e1abc2b5020cde095902f41e0d645a2ae6064bba5c  d_statement/logs/dcert_alt_cone.log
78518327057e69eaab3456c9f4cd8c64b0bc0173b33eafa7fd510643ee308582  d_statement/logs/dcert_alt_cone_ctrl_kappa0.log
d60bce0b27664e4c4bea9691a0792f6445dfce7742c6eabc374d3e796d010a63  d_statement/logs/dcert_alt_cone_ctrl_rot10.log
a8e0dc78c4263e6894946d595a2e125c1143e8dc3c0110afd4e938a797c50a7a  d_statement/logs/dcert_alt_d10.log
4d28f9c0695520423c14d367ebfc199bfdbe76717686a4ba8aaadbe01fe37a0f  d_statement/logs/dcert_alt_d10_ctrl_H1e-3.log
3e1be7779870f39aa1598507766f59427f68e61323155497a7293511df98470c  d_statement/logs/dcert_alt_d11.log
fa84187270ed87d9b105537eec44d1bde74becf175b40a84b52c24aef0d6df9b  d_statement/logs/dcert_alt_d11_ctrl_H1e-3.log
b44fba53dcf8cbae137b575f8b224817c32e0d32b82e83acc3a86a0d1a27e0cc  d_statement/logs/dcert_alt_d9.log
303062e5a4ad7d0935d907b58a1864a9b469123fdc5085b1c33dc555e0a5a00d  d_statement/logs/dcert_alt_d9_ctrl_H1e-3.log
ac9ffcb979c2e86d7393e93a3fbc5a0fb454e3270ebfcd80a4257c5341370499  d_statement/logs/dcert_alt_d_ctrl_h2beyond.log
60590a684c954bdcc611192303cb392a4887fdc65a0105a2590645ef72a6e735  d_statement/logs/dcert_alt_d_ctrl_tplus.log
c029fc2e14921af15f2fff3a9a734103db295f0293cdbbc4d6a4538055026dc7  d_statement/logs/dcert_alt_gl_ctrl.log
a2b8e2f423e3abf5761c9ae84b37e9f05281ff22aaa80f61a7073d81c5dba569  d_statement/logs/dcert_main_a.log
400e90580f769ef1f8a584ae5ff33cbb25c7600def096294e11f3dd59fc27443  d_statement/logs/dcert_main_a_ctrl_shift.log
6f88894076db5140bc4f4db19473f3127abf81d31fb70f290618be0fc00ee28a  d_statement/logs/dcert_main_a_ctrl_sides.log
5fbe0d4b0c0bf776fbd0c15ef0f0cd7183b439f4bae171e328bef88230ad79c9  d_statement/logs/dcert_main_b.log
261a091037a3385a06a9f3319d20a0639b1e8ab67d761067f08c4588ab6d08df  d_statement/logs/dcert_main_b_ctrl_a1.log
346fe22c4253d450d1b7b0171a78119fdcc84641518ab12967128c696505cb3a  d_statement/logs/dcert_main_b_ctrl_cover.log
bb7f13068825cd050a47d60e890a8c055144f5399cbd677fb102952d1c770b79  d_statement/logs/dcert_main_b_ctrl_m5.log
96064e578f28335982e07a591bc9f552f7f205097b182dbb390b7580357fbf09  d_statement/logs/dcert_main_b_ctrl_side.log
8eba5fff2ade349c04f0300491255380b38146b9e35fb8fb5405f7b831eee2cb  d_statement/logs/dcert_main_c10.log
b0e1057768e43b9c4c0c24f75491f8273421d951e80088b65ed9cf3b5f370327  d_statement/logs/dcert_main_c11.log
9660dcee86bceafc04fc268fbd3a8893318a42547a63627b9fc496ff5cbd8cd4  d_statement/logs/dcert_main_c9.log
4f10b274eaf36cb70699084e4c948f055c3a354619a3c83fbf78ef0cb54ddcc7  d_statement/logs/dcert_main_c9_ctrl_alpha.log
534503c18a37c0acdbf97cea6a1f0c1f4f20bdeea9d62607ca089ac3f84788aa  d_statement/logs/dcert_main_chain10.log
fae70f662d24a1daea40bb1a62733150a074b576b03ecfba99004505957f68bd  d_statement/logs/dcert_main_chain11.log
b082621eafd48bce0b179d3e4f21b5844a34eae566d7f0c739f57b640b403bdd  d_statement/logs/dcert_main_chain9.log
6ea1a78e621e48ad26fae49e8b8ce5fe88f9033140259864e052c2ee9a945725  d_statement/logs/dcert_main_chain_ctrl_side.log
2a0248255875ccac971d7257134ff654a87f00c06cf4310015a4dd28e70fd8ee  d_statement/logs/dcert_main_chaincheck.log
33864a8d307e3baf20662cd3c4e40b05ff454e9cbee77dd63ed9003ee72e6449  d_statement/logs/dcert_main_chaincheck_ctrl.log
cf9b67b76ac218bd7edc5537feb81a69f245b9392b27eff24a72e6f5f08d0821  d_statement/logs/dcert_main_cone.log
acecc0b710bd8b975d30434cc755373c04a484f10b26672cb45134b564e59a95  d_statement/logs/dcert_main_cone_ctrl_kappa0.log
6adf71ef4726abdfaa3e8a9a6df16b84b0465662f3d08dd861cf66f86ed511ae  d_statement/logs/dcert_main_cone_ctrl_rot10.log
575bed7d8b0909dfc503722b1e1b1af514eb9a0fea48668904885ba61d118e08  d_statement/logs/dcert_main_d10.log
4ecef99c4dfeba9dd3e2ec0f01b94ab405863b47dfc23b85fc0fe640d580867b  d_statement/logs/dcert_main_d10_ctrl_H1e-3.log
e067c12115618048b214d3d2266281d9d3ffd0f5d9ebdb71b2afd6f994102f3e  d_statement/logs/dcert_main_d11.log
cefb4ac1d545afcdc27a649b03b5a290b7a53a9823100ac24e2e1c54316df769  d_statement/logs/dcert_main_d11_ctrl_H1e-3.log
62c3c1153ed829009b8a2c7fa1659ae6b0dd6110a5c074a8ed81cb78cacfd038  d_statement/logs/dcert_main_d9.log
30769dd6892e35d53db65ede5e794895bcfcd508403258cbcff301ca7bd6b32e  d_statement/logs/dcert_main_d9_ctrl_H1e-3.log
67d12d680e7c4416e79247676d74121f3e476ef52588b468e23bf80e9a2633f0  d_statement/logs/dcert_main_d_ctrl_h2beyond.log
1009cf3eee9c7f89a1bc59d3c3fee21ddc5dca5bcb53614ee8136618dc697b0e  d_statement/logs/dcert_main_d_ctrl_tplus.log
a9ed27eaeaf0e4d743b0b3024bdef04b4b9a62471aaa3c9027a7ce8c33596896  d_statement/logs/dcert_main_gl_ctrl.log
fe8caf310a05b0afaf3980c474de3ed0e9bf8be03a6341235e3d98e34ec87c55  d_statement/logs/run_dcert_alt.log
39f3632837cb6bb27156a42f5cb8c2f998319d335970793965c8c0ff6e51cd61  d_statement/logs/run_dcert_main.log
6f9f2551ef955d53cfb02c8cdd8e5c42ee8efb3098cdf4232b30be88725304fe  h0/logs/a1_cert.log
e4338d65e7139423dc5dbc99d78b26256798b26b37c87908c6b312b9836997f5  h0/logs/a2_bulk_alt.log
08895776269f2e70b50f4b6ecddb3957f3ad18057de354bfdb31181a856725c1  h0/logs/a2_bulk_main.log
88acfd784d87eb2a51032d6659f7f2d695179359307b31401839bd35a83ba13a  h0/logs/a2_wedge_desc.log
cd3fb967fcee7167b4ff4cf2212f8eb413948c4a842270a7fb1b949b4946091c  h0/logs/a2_window_alt.log
7c27be6f9a930e6d68f7a7a4c267f8488169573e375825cd759736044cb9d277  h0/logs/a2_window_alt_talt.log
42d1001102f704c7f0aeb6e5c8ad7b68693958374f1036d29a2806c7072d9307  h0/logs/a2_window_main.log
5a85e99c637cb6718f9f4da38064c344b0f9c5ace1dca9f6226e90a654eacc66  h0/logs/a3/a3_block.log
22c91760ecaebdb62357bbe08b231762d099fe479ca1da70feb70e54840f64ae  h0/logs/a3/a3_cover_ctrl_window.log
b5513afbec348a4fe1b8234696628dc191ef01cf5a9c0b169560ca79b07a9980  h0/logs/a3/a3_cover_curve_o20.log
4f7ff0dabd7c14ddb2d7857c95f4fdbea3734af7087cac230d6d5e3f02af3c6c  h0/logs/a3/a3_cover_curve_o30.log
95a899b481a3c5c4eba903863738e02dd9ab449bf5d6ec6ff5b66d059a40a065  h0/logs/a3/a3_face_-1_o20.log
57b606febf2a58fb682a77a3ffd6e32579c7264f21f39343f1329c0ba9e33156  h0/logs/a3/a3_face_-1_o30.log
cd1a1d454b6d81470f26cf6282478733ad694790468cafc05693b0eb04f02522  h0/logs/a3/a3_face_1_o20.log
acce3b9ba736541a592385a3bb9dd53c977e129408cc45d3eae72719c0df73b0  h0/logs/a3/a3_face_1_o30.log
5997c5a881bbf0e61f4c8cba979193536b4f00b1a44736b315219cdb48d96259  h0/logs/a3/a3_face_ctrl_zero.log
a3bec64cc2505cd0e59f1879a4a99d85cb2f785877e04d321ffe13df73052005  h0/logs/a3/a3_window_ctrl_adjacent.log
e83f51a513c2d187f8433b90436496bee97f75f548548f882211b7ab94e2541f  h0/logs/a3/a3_window_ctrl_shift.log
8614bf5b6085866c7735eaa8565f4b17293faf0c4df273d97ca41f9eeeba2784  h0/logs/a3/a3_window_ctrl_sides.log
56e56ac8fe6a5d4fd69ba09f4eda7f310f68a67b2a33c39d7bd853dfe48ae409  h0/logs/a3/a3_window_o20.log
fc056c1be65bc3697d8b1ea33b0294775b395c1a389359eac278499af0ee1fd6  h0/logs/a3/a3_window_o30.log
07a67d48b26b3a9ea45bdd06f629c00b48410907b20fc0e89c68ac5e6f7377e3  h0/logs/a3/run_a3.log
7edd40c19cfd33b2b954697f1bb6f69f93e253ce263f4f9e82e64c43963194ca  h0/logs/a3_inN/a3_cover_curve_inN_o20.log
2ce77d216840654c5c232170309f727b3b742334b3699b6f373bd33e7cb35162  h0/logs/a3_inN/a3_face_-1_inN_x3lo_o20.log
cb8ebf55476a862edec33b9ca2817292fb0780e230093546f1dbe1aaff2b6682  h0/logs/a3_inN/a3_face_1_inN_fullface_ctrl.log
a2310337bf9b6720c30cae189af29085ceb140a1ac19e51e176dab6f09689482  h0/logs/a3_inN/a3_face_1_inN_x3lo_o20.log
f9cb50fbbe4f282f538c6a78d46e491ce4cd181c262cf26539cd26dbc178c439  h0/logs/a3_inN/a3_x3bound.log
167e03b020706614284061c5175a3db62becea5f59267bd3c8ca3f905fff3d31  h0/logs/a3_inN/run_a3_inN.log
a9b6cc1227687da6ab8dcce01091fb7bff239625af74cc1bd7e85341d4a188f2  h0/logs/a4/a4_cone.log
fc514faa06be8b25651dad748ce8bd7b2318217e64d1dc20e5a79ba4ff2c8083  h0/logs/a4/a4_run.log
aaae2d9b5e9004d403c16192b3121c0435e13d74518ce32712a0a14ab179de57  h0/logs/a4/a4_wss_alt.log
f0d33b37a3abfae14283e5f2d1e536c7912d1a645a59050fc25ce405b3d7710d  h0/logs/a4/a4_wss_alt_ctrl_z7.log
96359c33d0ee663df870e1bce64c05e8ea12902be9f617c3f5960931630dfc4b  h0/logs/a4/a4_wss_main.log
aca9e31ff94c4ccae0722dfe978c54f7ab2fcba3aa5c45a93f04168242d10a4a  h0/logs/a4/a4_wss_main_ctrl_z7.log
3b8509d718a52bfd4f1c723e305ec2f70ba39c025471cb669daafa4f70f9e9bf  itinerary/logs/arb_cmp_above.log
7f4f5a6442bcbc9fd447c8f6da125552b992b284ad9504dc89adb6a06f31abb1  itinerary/logs/arb_cmp_below.log
f0607a3ebf72bf5b7c38633083ea882021d088692a8d1f1b84065f9c1f19181d  itinerary/logs/arb_ctrl_homoclinic.log
e129ec065e88b518342b916200a6c7c4b610827c36ed299f14d1c023d980fa87  itinerary/logs/arb_ctrl_mirror.log
a177f3527cfcd5f058dbff3358bffd623086ff7d76bd2bea90afad645c9acf7d  itinerary/logs/arb_ctrl_pattern.log
09e794a4ba014b1d5431caba2a0ab644977b5e7e1eb57a3e12d25653d8dcae2a  itinerary/logs/arb_main.log
e9e4557c0345b3004a9bf8f0e07bc9d792cc075a89f09778e0bb2c23130f0e59  itinerary/logs/capd_alt.log
8c0835ea2ac7dfe86f97a25c7e77410e253780d0dd10b53dd2093b4c18b38a6f  itinerary/logs/capd_alt_ctrl_pattern.log
fd3151329d665c82295f261c74fe4347895b2d69c9086ec0d3a37c64db50bfb6  itinerary/logs/capd_cmp_above.log
20249e0a77b3fc130b2c8a2f5ee177f6eb56dcdff1f17d6ad13b3c64b0e3d7fe  itinerary/logs/capd_cmp_below.log
19e0acf108df831d1f9af5e89eb86e31cb42f767b5225364dfee4bdd10bcd0c1  itinerary/logs/capd_ctrl_block_etas.log
46ddd4298adfbd684a1416a057f17eb71519e3351e6b9610c22210e5408a06d6  itinerary/logs/capd_ctrl_block_etaz.log
d389ea77d036187b6d589c6fe0b8e826cc2bf9d7927f6e2c5116d97ec4b8292d  itinerary/logs/capd_ctrl_block_q.log
1e950fdd3289cddd796eb34f8eb49e293e38b7b857ff2a6b893ad61402d3c476  itinerary/logs/capd_ctrl_homoclinic.log
7297b3e652fd2d181a392ae9a2c47159b2330294fbd2807eae791355eb3963e7  itinerary/logs/capd_ctrl_mirror.log
87806e1df98bdf1cc798bf7b78aa9eb353a284d97fa5ff4a91443a166a703304  itinerary/logs/capd_ctrl_pattern.log
faf0a96c1f92686905cde23e0e20e9666af9bedeb2b8cd6685bb392b5e44fa60  itinerary/logs/capd_main.log
b5970a3a46078f8fca4795989894da38e069c8ef8942f6356d8bd6b92c82e506  itinerary/logs/run_engine_arb.log
cedf4c70fd6a04642ce78a8117c2a300994463e687e8c5aecf37c9d5daa7378f  itinerary/logs/run_engine_capd.log
9f317d4c0ceeacba0d9f1a557f8acb51863e377b1d409f7c2ef086c9f53b5642  itinerary/logs/run_engine_capd_alt.log
05f04156b66949f7a264ede76261604e0f02884cd4e3cde5e49c3d4701aaad7e  itinerary/logs/run_hits_in_N.log
91c3c8649e530421cdcc2cf1c8c676c805f5955a994ab9a757993d006fdb1c68  itinerary/logs/run_nr_disc.log
2f1c768860f593977d19a98b2d07d0605326346a3abc285962b09c21b460e6ea  itinerary/logs/run_separation.log
```

### A.3 Intermediate outputs of the runs of record, not published

Written by the runs into their output directory; a replay writes them again (`out/`). For `.gz` files the hash is
of the decompressed content. The (A2) piece lists are those of the (A2) runs of Section 3.

```
2a4266853f8a51b15e673e22259f0ed1bac13b6fe599034b1a46fd85ff7b0dba  d_statement/out/dcert_main_chain9.txt.gz
c2d3a2e625c2455a7de26867a1dc5ab7e6bffbcc75bd16b2ec30201293d0662c  d_statement/out/dcert_main_chain10.txt.gz
6aab10fd5328046d05ce939628ef60a6ef0ccadc1a66ad2d5d58be47cf27a587  d_statement/out/dcert_main_chain11.txt.gz
8417b3853ab883c475a0e11c77644df9456c9939025f168ece1af1bf2d28f8f3  d_statement/out/dcert_main_chainctrl.txt.gz
2d32fdd28535f770849fe232a70a6d5c4ab61a37e95835d6613da5387d73dfa2  d_statement/out/dcert_main_c9.json
f38e9ea91e6e741af3b999b05460f8f138ff85d2aeb80aca523f5573b7064fa4  d_statement/out/dcert_main_c10.json
f30f2f7c2a84d2ccf84704941e9c513b946bfbfb9eb560af1ea889dcde2199ac  d_statement/out/dcert_main_c11.json
654e9ab09c0696a2cdeb1c24ea4787d0631de38505a5d8c1f7fafbdcab6d076a  d_statement/out/dcert_main_c9ctrl.json
b3adcd546e58ee7142b0c0642d615bd94aae16c2c157847e6f41b6929eac8537  h0/out/a2_bulk_main_pieces.txt.gz
7887e6d9427911c0db63b99f2d5f9464f9eebd1ed81faca6bdfafe84a20898f8  d_statement/out/dcert_alt_chain9.txt.gz
289a9a7bdf6da72f255fa268e43bfe29cf8d368bf6ce81aa6a726318df4f3cb1  d_statement/out/dcert_alt_chain10.txt.gz
568901d131681e7d2099bcb5d5852b18479af03735327606d03353f45e24b8a3  d_statement/out/dcert_alt_chain11.txt.gz
4368a1de2f0a9dfbe8c273eeedf0518014440bad6f5703f92e0a5c3bd21f1a8c  d_statement/out/dcert_alt_chainctrl.txt.gz
916c1e7b6ccb06a7b1536aa4380bdc9092e2726b12b4f9dc1c2877b5372ecfe7  d_statement/out/dcert_alt_c9.json
32a74e9acb17a045cae623f0c6a978a65bea53fbbf0ae4ee797f2132b7331f73  d_statement/out/dcert_alt_c10.json
a4513d505a7cb4a08b0a90e2d4bdac42710ae3bd97dc3a9c2c6778da2989de5e  d_statement/out/dcert_alt_c11.json
7ee9a06b6ebc8a6b291c99df4356ebe5fe89a5c963d7fb1c1c3a8ac653aa4c20  d_statement/out/dcert_alt_c9ctrl.json
125d7b7efa0c8f2cb3e6546463becd05daaa9a9518157901bb6a8d981e653c8e  h0/out/a2_bulk_alt_pieces.txt.gz
eebd50fea34a935095d102c9f2d2ed346b0ab98f5cee6fceac1e1bd604feafcb  h0/out/a3/a3_W_pieces.txt
19c77d7264e8e650c0facafea19a045522ee4f593d989eea05b0050ad57fd87d  h0/out/a3/a3_Wadj_pieces.txt
988759c0b90a4b99db84550ab01098c442d757aeac3deb5ee3cbf2eca8b149b0  h0/out/a3/a3_Wshift_pieces.txt
8b1a76f7872de31c3df390b5ce6a5a008b0691d89eec1e90d5e4f8a1601a5bec  h0/out/a3/cover_o20/a3_cover_curve_pieces.txt
e4d1664e07c9058d8c6043dc5dc0a7ae10d306fcd5f4fe37dbf69873399afd85  h0/out/a3/cover_o30/a3_cover_curve_pieces.txt
33559711d88727bb1eee007db1ef52e8b0df877ce6fcfd81c193ce81602e80f6  h0/out/a3_inN/coverN_o20/a3_cover_curve_pieces.txt
```

### A.4 Programs and scripts (as published)

```
3d7c6fabb19b0331d32af51aab43e989fd880b0f9c8c8e7888d06e4cab16f4b9  d_statement/capd_dcert.cpp
c001161963eedb61426608fc939cbd3dc3fa02dfed8fca42c685b97f799e1716  d_statement/dcert_chain_check.py
333121374ce13dbc800e986759fe306e891706c94550abf202d9415f49bc0bbd  d_statement/dcert_cone.py
024a28cd62ed1631c07ac080b99457a1d4dd711666e763019089c79979f30571  d_statement/dcert_params.txt
60ec8b951f2d8d8dbd08478b4811535378517dbd382e015c8754ddc088492337  d_statement/run_dcert.sh
7c0917c565cf401b5dee94337eadf2a563e5f9edd1dc13025cc8e99cc30d9c39  d_statement/tucker_cone.py
9fdc21fc309439d79c324b5ea14baf761077898dff901cf634c29b8f7879033b  fetch_tucker.sh
d35df6abe7a63bdddd7af90018cb6c30d77def2124f1e1617bf2057fcc8eb5a7  h0/L_r.txt
47fe694daa543b6583aa5d8f58f863001b1cc57bc135e690de4c277111c0e010  h0/a1_cert.py
351be98d77dc48d087cd20542b5cd35ae4f71184d0e7332761d3126efa94ce98  h0/a2cert/a2_bulk.py
65bba0ef922c5632b518f6358f2f47bfbee7e1ab6e15a7143a081b78605416fc  h0/a2cert/a2_c0map.cpp
474d86cdcc86bc782f807b4463e8c33db31cab66132794975805b3968e8a48ef  h0/a2cert/a2_c1map.cpp
e2f9d0f6f900ee76a60819fabaabc126e95fa249319ddf4dcf987f61aead0036  h0/a2cert/a2_wedge_desc.py
c4a3f9ac2dc4a0cbec3ef81e59d699a6544ec8105f97991f0c61c3440ca04da9  h0/a2cert/a2_window.py
cae663edd0deeee2622f15e363414d9bc76c7af9a4fa06df76e084d30b2393f4  h0/a2cert/run_a2_bulk.sh
84bc989f4a5dcabc81a55c27de143c12dc258a9a37f4285f5a9e23a0a9dee2f9  h0/a2cert/run_a2_wedge_desc.sh
562e38a1330bf08be10624f28c416869728fa5014b887a1407c60f8d7676fb88  h0/a2cert/run_a2_window.sh
020c3ffd99090519921444b13790e3e35294edc452e16269509fbd000a9a8d92  h0/a3_block.py
ee9222210f184b2a2f41506a9b53257ca71c825f1e4a4a0ce7be0e4e4d40b627  h0/a3_cover.cpp
33ab824cba6c9955e857ffe44413b7164fa4bc8566f69ed8efd84c6bf2ecd49f  h0/a3_cover_curve.py
f5e512c6a5160a68004edcaa44ebb775f593cb597a8d8c03a22058f2f653413d  h0/a3_cover_inN.cpp
b381dc4d70e9864594b02aff4822a7af36c17f57ff6ed4d5b6b581b31a0ab24c  h0/a3_window.cpp
0354dd3c7552b1e2fea9a6875b96322c7159a6470a41bf0c92baf95cf3f967af  h0/a3_window_prep.py
91386a70eca0b62c41d90485680a15aa027215726ad8bf7b47a0d85d392fa006  h0/a3_window_prep_lib.py
c445cbd1c2c44e01e6c3df20a1599528bba037a5fe7f22e88dc72a2256bcae63  h0/a3_x3bound.py
069001c50b731b6e3f0e2d8aaa1aa6062947646d9ea83ac065bc7587fb4f812a  h0/a4_cone.py
7e73f09d1450ebcd90360bb8d0b1be9432a65a9272512163cb0e416dd3e8488f  h0/a4_wss.cpp
8c9e4eae76801dfaff13d06c9b78283f116bf7579478a4ba35dc7e0f937da305  h0/centre_curve.py
b5ef4d60853c887cb7255994b0d79b4294e0518f26beb1b52001e017be03edf1  h0/centre_curve.txt
d34a4dde74244fa8b69e5277c1f711a15b59a052752319119663312279fe2a38  h0/nr_cells.py
39141d23e6edf5abd111dad2f5afdc0db0090bc5812ca3f855217071fbc52976  h0/run_a1.sh
15f913adecf1e7a41da04a44f3e84c7ede58762c74c2b5f06dea42d17d3cdea7  h0/run_a3.sh
990ab1151da6741255a78434b663929bbdb3976df3d9b1228380df5fbb790f29  h0/run_a3_inN.sh
520ca156a5bb667e1e0071ea88dce4ef397599d004f91f4c74b10711dfbe50d6  h0/run_a4.sh
45a23589e7050b21b19010d71c70e973381ee45f3112d8ed03bf3ea9799a3a7a  itinerary/arb_itinerary.c
c112c8957a09b7cf92f4ba437b257e3148e3b7593dc86abaf157ed7150434b5c  itinerary/capd_itinerary.cpp
3762a6a825e09ed40c661f679df8ccc9aea14001fca8a7aeafd25095cc6df654  itinerary/hits_in_N.py
d4e39cf576bb2685e2a979dde67465d3192f676f6bb15da1195804985f9d4a16  itinerary/nr_disc.py
81857c3b99f2603ac26b28818c0ff1a13eaaf09c1214afe6a40cee3c0369f7da  itinerary/run_engine.sh
8a5ce5dff4184968665ec608c6d54561fe2238b6e9b1f8806dcf08de3a60c508  itinerary/run_hits_in_N.sh
47dab9f8fe9270f820947721f9ae788e288f62293ccb752b1b073be1a7493df6  itinerary/run_nr_disc.sh
bf682589dddd9ad8ea79e1cdd10333e1576cc5bdce7ce9f1ae958dcbbbf39304  itinerary/run_separation.sh
f8f264c951cdf28c7aac9906b3cb810f3622ae800b648b98930616e94e8615ba  itinerary/separation_check.py
```

## Appendix B. Sources of the (A2) logs

SHA-256 printed in the (A2) logs, and of the published file where it differs (Section 3).

```
as run  published  file
83cf9d5327b7c543e6b807d6a65d5273b38a0661fcd82f59287502f4e2ee8ab5  7c0917c565cf401b5dee94337eadf2a563e5f9edd1dc13025cc8e99cc30d9c39  d_statement/tucker_cone.py
d35df6abe7a63bdddd7af90018cb6c30d77def2124f1e1617bf2057fcc8eb5a7  (same)  h0/L_r.txt
26cdec80c28c8ab8808fd6eeed77fa04a8338f6ac0be4fdf269fc0d13665f4a0  351be98d77dc48d087cd20542b5cd35ae4f71184d0e7332761d3126efa94ce98  h0/a2cert/a2_bulk.py
d46326432000e01be7bc8fec251508773be0cb65a2a89cbeb6aaf81b14992021  65bba0ef922c5632b518f6358f2f47bfbee7e1ab6e15a7143a081b78605416fc  h0/a2cert/a2_c0map.cpp
1b7f1c9cf38596b647fb610abd58e994c26374a5232a3ea8a3733acafd4ee0a3  474d86cdcc86bc782f807b4463e8c33db31cab66132794975805b3968e8a48ef  h0/a2cert/a2_c1map.cpp
178e3336bd6823ff9b6ddb988da170408731f586e553b29c91466f38404796a4  e2f9d0f6f900ee76a60819fabaabc126e95fa249319ddf4dcf987f61aead0036  h0/a2cert/a2_wedge_desc.py
7bbf23534fad5d51be4cf3a1b230fddda02ac74d934c576f5eb16c089c06efec  c4a3f9ac2dc4a0cbec3ef81e59d699a6544ec8105f97991f0c61c3440ca04da9  h0/a2cert/a2_window.py
8ee95f8910dcf52daa242e01e2336a15f94395ace42368231a20d0d0e9abdb4e  c4a3f9ac2dc4a0cbec3ef81e59d699a6544ec8105f97991f0c61c3440ca04da9  h0/a2cert/a2_window.py
2ef58bb3dbc8f443822fcd8e859b1d01beff147dfe7e9abb2f739dba28d2ca8a  cae663edd0deeee2622f15e363414d9bc76c7af9a4fa06df76e084d30b2393f4  h0/a2cert/run_a2_bulk.sh
0d3d30119bbf8ec8a68654eb0f41c0ddb4e29496d52c68f441768be39fc1ea73  562e38a1330bf08be10624f28c416869728fa5014b887a1407c60f8d7676fb88  h0/a2cert/run_a2_window.sh
96e4441a3ec70801520694cec500ee7b1fea5a780b7bd7fec16125db3135510f  562e38a1330bf08be10624f28c416869728fa5014b887a1407c60f8d7676fb88  h0/a2cert/run_a2_window.sh
b5ef4d60853c887cb7255994b0d79b4294e0518f26beb1b52001e017be03edf1  (same)  h0/centre_curve.txt
```

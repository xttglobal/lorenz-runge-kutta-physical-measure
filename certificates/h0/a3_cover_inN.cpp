// Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
// a3_cover_inN.cpp -- copy of a3_cover.cpp with the face boxes as affine sets in Tucker's frame (no hull in x, y),
// for the in-N check of (A3) items (iii) and (iv).  CAPD 6.1.0, filib.
// Lorenz (10, 28, 8/3), Σ = {z = 27}, downward crossings (IPoincareMap, PlusMinus).  C^0 sets.
//   curve <pieces file> <order>   pieces "s_lo s_hi Ylo Yhi ..." (a3_window_prep.py format) of X̄_R: each box
//                                 [s_lo,s_hi] x [Ylo,Yhi] x {27} starts downward (x y - 27β < 0) and has a first downward
//                                 return to Σ (finite time).  Prints "BAD k" for each piece that fails; last line
//                                 CERTIFIED iff none fails.
//   face <sign> <e> <e3> <n2> <n3> <depth> <order>   the exit face {x1 = sign*e, |x2| <= e, |x3| <= e3} in Tucker's
//                                 eigen-coordinates, cut into n2 x n3 boxes, each bisected up to <depth> times on failure:
//                                 every box has a first downward crossing of Σ.  Last line CERTIFIED iff all do.
// With A3_RF=<ResultFile> in the environment, a return counts only if its enclosure lies in N (closed cells of the
// ResultFile and their S-images), as in capd_dcert.cpp.
#include <iostream>
#include <fstream>
#include <sstream>
#include <vector>
#include <string>
#include <functional>
#include "capd/capdlib.h"
using namespace std;
using namespace capd;

static interval rat(const string& t) { size_t i = t.find('/'); if (i == string::npos) return interval(atof(t.c_str()));
  return interval(atof(t.substr(0, i).c_str())) / interval(atof(t.substr(i + 1).c_str())); }

// ---- Tucker's N, closed-cell test: verbatim port of d_statement/capd_dcert.cpp loadCells / oddCentres / cellsMet / inN
#include <set>
static set<pair<long, long>> RAW;
static void loadCells(const string& fn) {
  ifstream in(fn); string line; if (!in) throw runtime_error("cannot open ResultFile");
  while (getline(in, line)) {
    istringstream s(line); long u, v, sc; if (!(s >> u >> v >> sc)) continue;
    if (sc != 8 || u % 2 == 0 || v % 2 == 0) throw runtime_error("ResultFile format");
    RAW.insert({u, v});
  }
}
static interval NK2, NK3;
static vector<long> oddCentres(interval I) {
  double a = I.leftBound(), b = I.rightBound();
  long lo = (long)floor((a - 1) / 2) * 2 + 1 - 2, hi = (long)ceil((b + 1) / 2) * 2 + 1 + 2;
  vector<long> out;
  for (long c = lo; c <= hi; c += 2)
    if (interval(c + 1) >= interval(a) && interval(c - 1) <= interval(b)) out.push_back(c);
  return out;
}
static bool inN(interval x, interval y) {
  interval x1 = (y - NK3 * x) / (NK2 - NK3), x2 = x - x1;
  vector<long> U = oddCentres(interval(256) * x1), V = oddCentres(interval(256) * x2);
  if (U.empty() || V.empty()) throw runtime_error("empty cell list");
  for (long u : U) for (long v : V) if (!RAW.count({u, v}) && !RAW.count({-u, -v})) return false;
  return true;
}
static bool CHECKN = false; static long NOTINN = 0;

int main(int argc, char** argv) {
  cout.precision(17);
  if (argc < 3) { cerr << "usage: see header" << endl; return 2; }
  string mode = argv[1];
  interval BETA = interval(8.0) / interval(3.0), S = sqrt(interval(1201.0));
  interval K2 = (interval(9.0) + S) / interval(20.0), K3 = (interval(9.0) - S) / interval(20.0);
  int order = atoi(argv[argc - 1]);
  NK2 = K2; NK3 = K3;
  if (getenv("A3_RF")) { loadCells(getenv("A3_RF")); CHECKN = true; cout << "checking returns in N (ResultFile " << getenv("A3_RF") << ")" << endl; }
  IMap vf("par:rho,beta;var:x,y,z;fun:10*(y-x),rho*x-y-x*z,x*y-beta*z;");
  vf.setParameter("rho", interval(28.0)); vf.setParameter("beta", BETA);
  IOdeSolver solver(vf, order);
  ICoordinateSection sec(3, 2, interval(27.0));
  IPoincareMap pm(solver, sec, poincare::PlusMinus);
  pm.setMaxReturnTime(30.0);
  // returns true iff the set x + C r0 has a certified first downward crossing of Σ
  auto ret = [&](const IVector& x, const IMatrix& C, const IVector& r0, interval& rt, IVector& h) -> bool {
    try { C0Rect2Set s(x, C, r0); h = pm(s, rt); if (CHECKN && !inN(h[0], h[1])) { ++NOTINN; return false; } return true; }
    catch (...) { return false; }
  };
  if (mode == "curve") {
    vector<array<double, 4>> P; ifstream in(argv[2]); string line;
    while (getline(in, line)) { if (line.empty() || line[0] == '#') continue; istringstream s(line); array<double, 4> p;
      s >> p[0] >> p[1] >> p[2] >> p[3]; P.push_back(p); }
    int bad = 0; double tmax = 0, tmin = 1e300;
    for (size_t k = 0; k < P.size(); ++k) {
      interval X(P[k][0], P[k][1]), Y(P[k][2], P[k][3]);
      IVector x(3), r0(3); IMatrix C = IMatrix::Identity(3);
      x[0] = X.mid().leftBound(); x[1] = Y.mid().leftBound(); x[2] = 27.0;
      r0[0] = X - x[0]; r0[1] = Y - x[1]; r0[2] = interval(0.0);
      interval zd = X * Y - interval(27.0) * BETA; interval rt; IVector h;
      if (!(zd.rightBound() < 0) || !ret(x, C, r0, rt, h)) { cout << "BAD " << k << endl; ++bad; continue; }
      tmax = std::max<double>(tmax, rt.rightBound()); tmin = std::min<double>(tmin, rt.leftBound());
    }
    cout << "pieces " << P.size() << " bad " << bad << " return times in [" << tmin << ", " << tmax << "]" << endl;
    if (CHECKN) cout << "returns not in N (counted as failures): " << NOTINN << endl;
    cout << (bad == 0 ? "CERTIFIED" : "NOT CERTIFIED: " + to_string(bad) + " pieces") << endl;
    return bad == 0 ? 0 : 1;
  }
  if (mode == "face") {
    int sign = atoi(argv[2]); interval E = rat(argv[3]), E3 = rat(argv[4]);  /* n2, n3 powers of 2: grid fractions exact */ int n2 = atoi(argv[5]), n3 = atoi(argv[6]), depth = atoi(argv[7]);
    long nbox = 0, nfail = 0; double tmax = 0;
    // box in (x1, x2, x3): x1 = sign*e, x2 in [a, b], x3 in [c, d]; as a set: x = P (x1, x2), z = x3, so
    // centre (P(x1, m2), m3) plus C = columns P e2 and e3 times radii.  P = [[1, 1], [K2, K3]].
    std::function<bool(double, double, double, double, int)> rec = [&](double a, double b, double c, double d, int lev) -> bool {
      IVector x(3), r0(3); IMatrix C(3, 3);
      // a, b, c, d are dyadic fractions of [-1, 1]; the box is x2 in E*[a,b], x3 in E3*[c,d] (hull taken outward)
      interval x1 = interval(sign) * E, X2 = E * interval(a, b), X3 = E3 * interval(c, d);
      interval m2 = interval(X2.mid().leftBound()), m3 = interval(X3.mid().leftBound());
      interval r2 = X2 - m2, r3 = X3 - m3;
      // the face box as an affine set: x + [v1 v2 v3] (q1, r2', r3), v1 = (1, K2, 0) (x1), v2 = (1, K3, 0) (x2), v3 = e_z;
      // the centre's rounding error is written in (x1, x2) and absorbed into q1 (tiny) and r2'.
      interval cx = x1 + m2, cy = K2 * x1 + K3 * m2;
      x[0] = cx.mid().leftBound(); x[1] = cy.mid().leftBound(); x[2] = m3.leftBound();
      interval ex = cx - x[0], ey = cy - x[1];
      interval q1 = (K3 * ex - ey) / (K3 - K2), q2 = (ey - K2 * ex) / (K3 - K2);
      C[0][0] = 1; C[1][0] = K2; C[2][0] = 0;
      C[0][1] = 1; C[1][1] = K3; C[2][1] = 0;
      C[0][2] = 0; C[1][2] = 0;  C[2][2] = 1;
      r0[0] = q1; r0[1] = r2 + q2; r0[2] = r3 + (m3 - x[2]);
      ++nbox; interval rt; IVector h;
      if (ret(x, C, r0, rt, h)) { tmax = std::max<double>(tmax, rt.rightBound()); return true; }
      if (lev >= depth) { ++nfail; cout << "BAD x2 [" << a << "," << b << "] x3 [" << c << "," << d << "]" << endl; return false; }
      double mb = (a + b) / 2, md = (c + d) / 2; bool ok = true;
      ok &= rec(a, mb, c, md, lev + 1); ok &= rec(mb, b, c, md, lev + 1); ok &= rec(a, mb, md, d, lev + 1); ok &= rec(mb, b, md, d, lev + 1);
      return ok;
    };
    // A3_X3LO = f (a dyadic fraction of e3): cover only x3 in [f*e3, e3]; rows entirely below are skipped.
    double x3lo = getenv("A3_X3LO") ? atof(getenv("A3_X3LO")) : -1.0;
    if (x3lo > -1.0) cout << "face restricted to x3 >= " << x3lo << " * e3" << endl;
    for (int i = 0; i < n2; ++i) for (int j = 0; j < n3; ++j)
      if (-1.0 + 2.0 * (j + 1) / n3 > x3lo) rec(-1.0 + 2.0 * i / n2, -1.0 + 2.0 * (i + 1) / n2, -1.0 + 2.0 * j / n3, -1.0 + 2.0 * (j + 1) / n3, 0);
    cout << "face x1 = " << sign << "*" << argv[3] << ", |x3| <= " << argv[4] << ": boxes tried " << nbox << " failed leaves " << nfail << " max return time " << tmax << endl;
    if (CHECKN) cout << "returns not in N (counted as failures, before bisection): " << NOTINN << endl;
    cout << (nfail == 0 ? "CERTIFIED" : "NOT CERTIFIED: " + to_string(nfail) + " boxes") << endl;
    return nfail == 0 ? 0 : 1;
  }
  cerr << "unknown mode" << endl; return 2;
}

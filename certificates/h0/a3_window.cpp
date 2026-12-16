// Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
// a3_window.cpp -- (A3) item (ii).  CAPD 6.1.0, filib intervals.
// Lorenz (10, 28, 8/3).  Input: a file of pieces of the centre curve X̄_R over a window W = [s_0, s_n], one line per piece
//   s_lo s_hi Ylo Yhi dYlo dYhi     (outward-rounded doubles: s in [s_lo, s_hi] => Y(s) in [Ylo,Yhi], Y'(s) in [dYlo,dYhi])
// made by a3_window_prep.py from the exact spline.  For each piece, the box {s} x [Ylo,Yhi] x {27} is flowed to the first
// downward crossing of z = e3 (IPoincareMap, PlusMinus) with C^1 data.  Checks, in Tucker's eigen-coordinates
// x1 = (K3 x - y)/(K3 - K2), x2 = (y - K2 x)/(K3 - K2):
//   P1  the hit lies in the top face: |x1|, |x2| <= e;
//   P2  along the curve, dx1/ds > sqrt(a) |dx2/ds| (tangent = DP (1, Y', 0));
//   P3  z < 27 on (0, t_hit]: a C^0 solution curve to t_hit.right, checked on time pieces (z < 27, or z' < 0 there);
//   P4  at the two end points s_0, s_n:  x1 + sqrt(a)|x2| < 0 at s_0 and x1 - sqrt(a)|x2| > 0 at s_n  (side = +1), or
//       the reverse (side = -1).
// With item (i) (a3_block.py: graph x1 = w(x2, x3), w(0, x3) = 0, |Δw| <= sqrt(a)|Δx2| at fixed x3) this gives
// exactly one s in W whose hit lies on the graph.
// usage: a3_window <pieces file> <e> <e3> <sqrt_a> <side +1|-1> <order> [swap]
//   swap (control): P4 tests s_n against the sign required at s_0 and s_0 against that at s_n.
// Last line: CERTIFIED or NOT CERTIFIED: <first failure>.
#include <iostream>
#include <fstream>
#include <sstream>
#include <vector>
#include <string>
#include <cmath>
#include "capd/capdlib.h"
using namespace std;
using namespace capd;

static string FAIL;
static string line1(const string& s) { size_t i = s.find_first_of("\n\r"); return i == string::npos ? s : s.substr(0, i); }
static void fail(const string& s0) { string s = line1(s0); cout << "FAIL: " << s << endl; if (FAIL.empty()) FAIL = s; }
static string I(interval x) { ostringstream o; o.precision(17); o << "[" << x.leftBound() << ", " << x.rightBound() << "]"; return o.str(); }

// p/q -> enclosing interval
static interval rat(const string& t) { size_t i = t.find('/'); if (i == string::npos) return interval(atof(t.c_str()));
  return interval(atof(t.substr(0, i).c_str())) / interval(atof(t.substr(i + 1).c_str())); }

struct Piece { double s0, s1, y0, y1, d0, d1; };

int main(int argc, char** argv) {
  cout.precision(17);
  if (argc < 7) { cerr << "usage: a3_window <pieces> <e> <e3> <sqrt_a> <side> <order> [swap]" << endl; return 2; }
  vector<Piece> P;
  { ifstream in(argv[1]); string line;
    while (getline(in, line)) { if (line.empty() || line[0] == '#') continue; istringstream s(line); Piece p;
      s >> p.s0 >> p.s1 >> p.y0 >> p.y1 >> p.d0 >> p.d1; P.push_back(p); } }
  interval E = rat(argv[2]), E3 = rat(argv[3]); double e = E.leftBound(), sa = atof(argv[4]);  /* e: lower end of the face half-width */ int side = atoi(argv[5]), order = atoi(argv[6]);
  bool swapEnds = argc > 7 && string(argv[7]) == "swap";   // control: the sign test with the two ends exchanged
  interval BETA = interval(8.0) / interval(3.0), S = sqrt(interval(1201.0));
  interval K2 = (interval(9.0) + S) / interval(20.0), K3 = (interval(9.0) - S) / interval(20.0), DK = K3 - K2;
  interval SA(sa);
  cout << "pieces " << P.size() << "  W = [" << P.front().s0 << ", " << P.back().s1 << "]  e = " << e << "  e3 = " << I(E3)
       << "  sqrt_a = " << sa << "  side = " << side << "  order = " << order << endl;

  IMap vf("par:rho,beta;var:x,y,z;fun:10*(y-x),rho*x-y-x*z,x*y-beta*z;");
  vf.setParameter("rho", interval(28.0)); vf.setParameter("beta", BETA);
  IOdeSolver solver(vf, order);
  ICoordinateSection sec(3, 2, E3);
  IPoincareMap pm(solver, sec, poincare::PlusMinus);
  pm.setMaxReturnTime(20.0);
  IOdeSolver solver0(vf, order);
  ITimeMap tm(solver0);

  auto setOf = [](interval X, interval Y, IVector& x, IMatrix& C, IVector& r0) {
    x = IVector(3); C = IMatrix::Identity(3); r0 = IVector(3);
    x[0] = X.mid().leftBound(); x[1] = Y.mid().leftBound(); x[2] = 27.0;
    r0[0] = X - x[0]; r0[1] = Y - x[1]; r0[2] = interval(0.0);
  };
  auto eig = [&](interval X, interval Y, interval& a1, interval& a2) { a1 = (K3 * X - Y) / DK; a2 = (Y - K2 * X) / DK; };

  double minRatio = 1e300, maxX1 = 0, maxX2 = 0; size_t nTimeCovered = 0;
  for (size_t k = 0; k < P.size(); ++k) {
    const Piece& p = P[k];
    interval X(p.s0, p.s1), Y(p.y0, p.y1), dY(p.d0, p.d1);
    IVector x, r0; IMatrix C;
    setOf(X, Y, x, C, r0);
    // start must be a downward crossing of z = 27: z' = x y - 27 beta < 0 on the box
    interval zd0 = X * Y - interval(27.0) * BETA;
    if (!(zd0.rightBound() < 0)) { fail("piece " + to_string(k) + ": start not downward"); break; }
    try {
      C1Rect2Set s1(x, C, r0); IMatrix mon(3, 3); interval rt;
      IVector h = pm(s1, mon, rt);
      IMatrix D = pm.computeDP(h, mon, rt);
      interval t0 = D[0][0] + D[0][1] * dY, t1 = D[1][0] + D[1][1] * dY;
      interval a1, a2, b1, b2; eig(h[0], h[1], a1, a2); eig(t0, t1, b1, b2);
      // P1
      if (!(abs(a1).rightBound() <= e) || !(abs(a2).rightBound() <= e)) { fail("piece " + to_string(k) + ": hit off the face x1 " + I(a1) + " x2 " + I(a2)); break; }
      maxX1 = std::max<double>(maxX1, abs(a1).rightBound()); maxX2 = std::max<double>(maxX2, abs(a2).rightBound());
      // P2 (side +1: dx1/ds > 0; side -1: dx1/ds < 0)
      interval g = interval(side) * b1 - SA * abs(b2);
      if (!(g.leftBound() > 0)) { fail("piece " + to_string(k) + ": monotonicity dx1/ds " + I(b1) + " dx2/ds " + I(b2)); break; }
      minRatio = std::min<double>(minRatio, (interval(side) * b1 / abs(b2)).leftBound());
      // P3
      C0Rect2Set s0(x, C, r0);
      ITimeMap::SolutionCurve sol(0.0);
      tm(interval(rt.rightBound()), s0, sol);
      // time pieces [te[j], te[j+1]], endpoints computed once: they cover [0, T] if te is nondecreasing from 0 to T,
      // and the solution curve must be defined on all of [0, T]
      int NT = 400; double T = rt.rightBound();
      vector<double> te(NT + 1);
      for (int j = 0; j <= NT; ++j) te[j] = T * j / NT;
      te[0] = 0.0; te[NT] = T;
      bool tcov = sol.getLeftDomain() <= 0.0 && sol.getRightDomain() >= T;
      for (int j = 0; j < NT; ++j) tcov = tcov && te[j] <= te[j + 1];
      if (!tcov) { fail("piece " + to_string(k) + ": time pieces do not cover [0, t_hit]"); break; }
      ++nTimeCovered;
      for (int j = 0; j < NT; ++j) {
        interval tj(te[j], te[j + 1]);
        IVector v = sol(tj);
        interval zdot = v[0] * v[1] - BETA * v[2];
        if (!(v[2].rightBound() < 27.0) && !(zdot.rightBound() < 0)) { fail("piece " + to_string(k) + ": z >= 27 possible at t in " + I(tj)); break; }
      }
      if (!FAIL.empty()) break;
      if (k % 50 == 0 || k + 1 == P.size())
        cout << "piece " << k << " s " << I(X) << " t " << I(rt) << " x1 " << I(a1) << " x2 " << I(a2) << " dx1/ds " << I(b1)
             << " dx2/ds " << I(b2) << endl;
    } catch (exception& ex) { fail("piece " + to_string(k) + ": CAPD: " + ex.what()); break; }
    catch (...) { fail("piece " + to_string(k) + ": CAPD: unknown exception"); break; }
  }
  // P4: end points
  if (FAIL.empty()) {
    for (int end = 0; end < 2; ++end) {
      int ee = swapEnds ? 1 - end : end;   // which end is tested against which sign
      const Piece& p = ee == 0 ? P.front() : P.back();
      double s = ee == 0 ? p.s0 : p.s1;
      // the end point's Y lies in the piece enclosure; a point-sized box in s
      interval X(s), Y(p.y0, p.y1);
      IVector x, r0; IMatrix C; setOf(X, Y, x, C, r0);
      try {
        C0Rect2Set s0(x, C, r0); interval rt;
        IVector h = pm(s0, rt);
        interval a1, a2; eig(h[0], h[1], a1, a2);
        interval want = end == 0 ? interval(-side) * a1 - SA * abs(a2) : interval(side) * a1 - SA * abs(a2);
        cout << "end " << (ee == 0 ? "s_0" : "s_n") << " tested as " << (end == 0 ? "s_0" : "s_n") << " = " << s << ": x1 " << I(a1) << " x2 " << I(a2) << endl;
        if (!(want.leftBound() > 0)) fail(string("sign at ") + (end == 0 ? "s_0" : "s_n"));
      } catch (exception& ex) { fail(string("end point: CAPD: ") + ex.what()); }
      catch (...) { fail("end point: CAPD: unknown exception"); }
    }
  }
  if (FAIL.empty()) cout << "min side*(dx1/ds)/|dx2/ds| = " << minRatio << "  max|x1| = " << maxX1 << "  max|x2| = " << maxX2 << endl;
  cout << "pieces whose 400 time pieces (shared endpoints) cover [0, t_hit]: " << nTimeCovered << " of " << P.size() << endl;
  cout << (FAIL.empty() ? "CERTIFIED" : "NOT CERTIFIED: " + FAIL) << endl;
  return FAIL.empty() ? 0 : 1;
}

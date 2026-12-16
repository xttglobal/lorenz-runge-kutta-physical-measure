// Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
// a4_wss.cpp -- (A4): the strong stable manifold W^ss(0) of the Lorenz origin misses cl N.
// Part (b): backward orbits of the exit faces F+- = {x2 = +-delta, |x1|, |x3| <= kappa delta} (Tucker eigen-coordinates
// x = x1 + x2, y = K2 x1 + K3 x2, z = x3) under the Lorenz flow (10, 28, 8/3), time-reversed field, CAPD 6.1.0 filib.
// Each face is cut into n x n pieces. Checks, per piece, rigorously:
//   (Z) the enclosure of the backward orbit over [0, T] has z < ZMAX (ZMAX = 27: never reaches Sigma);
//   (V) at time T, V = x^2 + y^2 + (z - 38)^2 > VMIN (VMIN = 1541).
// usage: a4_wss <main|alt> den kden n T ZMAX VMIN   (face x2 = +-1/den, |x1|, |x3| <= 1/kden, exact)      prints per-face summary and "RESULT: CERTIFIED"/"NOT CERTIFIED"
#include <iostream>
#include <string>
#include <cstdio>
#include <vector>
#include "capd/capdlib.h"
using namespace std;
using namespace capd;
static string I(const interval& v) { char b[128]; snprintf(b, sizeof b, "[%.9g,%.9g]", v.leftBound(), v.rightBound()); return b; }
template <class S>
static bool run(int order, double den, double kden, int n, double T, double ZMAX, double VMIN) {
  interval BETA = interval(8.0) / interval(3.0);
  IMap vf("par:rho,beta;var:x,y,z;fun:-10*(y-x),-(rho*x-y-x*z),-(x*y-beta*z);");
  vf.setParameter("rho", interval(28.0)); vf.setParameter("beta", BETA);
  IOdeSolver solver(vf, order); ITimeMap tm(solver);
  interval SQ = sqrt(interval(1201.0)), K2 = (interval(9.0) + SQ) / interval(20.0), K3 = (interval(9.0) - SQ) / interval(20.0);
  bool ok = true; int nTimeCovered = 0;
  for (int sg = 1; sg >= -1; sg -= 2) {
    double zmaxSeen = -1e300, vminSeen = 1e300; int bad = 0;
    for (int i = 0; i < n; ++i) for (int j = 0; j < n; ++j) {
      // exact rational face: delta = 1/DEN, kappa*delta = 1/(KDEN); every bound is an interval enclosure of the rational,
      // and each piece is the hull of its two enclosed end points, so the pieces cover the exact face
      interval KD = interval(1.0) / interval(kden);
      auto endp = [&](int m) { return -KD + interval(2.0) * KD * interval(double(m)) / interval(double(n)); };
      interval x1(endp(i).leftBound(), endp(i + 1).rightBound());
      interval x3(endp(j).leftBound(), endp(j + 1).rightBound());
      interval x2 = interval(double(sg)) / interval(den);
      // affine set in the eigen-frame: Lorenz point = c + C r, c = image of (mid x1, x2, mid x3), C columns e1, e3
      // (exact up to the interval K2, K3), r = (x1 - mid x1, 0, x3 - mid x3)
      interval m1(x1.mid().leftBound()), m3(x3.mid().leftBound());
      IVector x(3), r0(3); IMatrix C(3, 3);
      x[0] = m1 + x2; x[1] = K2 * m1 + K3 * x2; x[2] = m3;
      C[0][0] = 1; C[1][0] = K2; C[2][0] = 0;  C[0][1] = 1; C[1][1] = K3; C[2][1] = 0;  C[0][2] = 0; C[1][2] = 0; C[2][2] = 1;
      r0[0] = x1 - m1; r0[1] = interval(0.0); r0[2] = x3 - m3;
      try {
        S s(x, C, r0);
        ITimeMap::SolutionCurve sol(0.0);
        IVector e = tm(interval(T), s, sol);
        // time pieces [te[k], te[k+1]], endpoints computed once; they cover [0, T] if te is nondecreasing from 0 to T,
        // and the solution curve must be defined on all of [0, T]
        int NT = 2000; bool pz = true;
        vector<double> te(NT + 1);
        for (int k = 0; k <= NT; ++k) te[k] = T * k / NT;
        te[0] = 0.0; te[NT] = T;
        bool tcov = sol.getLeftDomain() <= 0.0 && sol.getRightDomain() >= T;
        for (int k = 0; k < NT; ++k) tcov = tcov && te[k] <= te[k + 1];
        if (!tcov) pz = false; else ++nTimeCovered;
        for (int k = 0; k < NT && tcov; ++k) {
          interval tk(te[k], te[k + 1]);
          IVector v = sol(tk);
          zmaxSeen = std::max<double>(zmaxSeen, v[2].rightBound());
          if (!(v[2].rightBound() < ZMAX)) pz = false;
        }
        interval V = sqr(e[0]) + sqr(e[1]) + sqr(e[2] - interval(38.0));
        vminSeen = std::min<double>(vminSeen, V.leftBound());
        bool pv = V.leftBound() > VMIN;
        if (!pz || !pv) { ++bad; if (bad <= 3) cout << "  face " << sg << " piece (" << i << "," << j << ") FAIL" << (pz ? "" : " Z") << (pv ? "" : " V") << " V(T) " << I(V) << endl; }
      } catch (exception& ex) { ++bad; string m = ex.what(); for (auto& c : m) if (c == '\n') c = ' '; cout << "  face " << sg << " piece (" << i << "," << j << ") CAPD FAIL " << m.substr(0, 100) << endl; }
    }
    cout << "face x2 = " << (sg > 0 ? "+" : "-") << "delta: pieces " << n * n << ", failed " << bad << ", max z over [0,T] " << zmaxSeen
         << " (need < " << ZMAX << "), min V(T) " << vminSeen << " (need > " << VMIN << ")" << endl;
    if (bad) ok = false;
  }
  cout << "pieces whose " << 2000 << " time pieces (shared endpoints) cover [0, T]: " << nTimeCovered << " of " << 2 * n * n << endl;
  return ok;
}
int main(int argc, char* argv[]) {
  cout.precision(12);
  if (argc < 8) { cerr << "usage: a4_wss <main|alt> den kden n T ZMAX VMIN" << endl; return 2; }
  // delta = 1/den and kappa*delta = 1/kden, given as integers den, kden (exact rationals)
  string E = argv[1]; double den = atof(argv[2]), kden = atof(argv[3]); int n = atoi(argv[4]);
  double T = atof(argv[5]), ZMAX = atof(argv[6]), VMIN = atof(argv[7]);
  cout << "engine " << E << " delta 1/" << den << " kappa*delta 1/" << kden << " n " << n << " T " << T << " ZMAX " << ZMAX << " VMIN " << VMIN << endl;
  bool ok = (E == "alt") ? run<C0HORect2Set>(30, den, kden, n, T, ZMAX, VMIN) : run<C0Rect2Set>(20, den, kden, n, T, ZMAX, VMIN);
  cout << "RESULT: " << (ok ? "CERTIFIED" : "NOT CERTIFIED") << endl;
  return ok ? 0 : 1;
}

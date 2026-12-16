// Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
// capd_itinerary.cpp -- certified itinerary of the unstable branch W^u(0)+ of the Lorenz origin
// on the section {z = zsec}, downward crossings (CAPD 6.1.0, interval arithmetic, C0 Taylor/Lohner).
//
// Step (i): isolating block B = {|u|<=delta, |s|<=etas, |z|<=etaz} in coordinates
//   x = u + s, y = a0 u + b0 s, z = z   (a0, b0 doubles close to the eigenvector slopes at 0),
//   checked here in interval arithmetic: s s' < 0 on |s|=etas, z z' < 0 on |z|=etaz, u u' > 0 on |u|=delta,
//   and the cone condition: Q A + A^T Q positive definite (Gershgorin) for every A in the interval hull
//   of DG(B), Q = diag(1,-q,-q), q >= 1. Then (argument in the accompanying paper) the face
//   D = {u = side*delta} of B contains a point of W^u(0) on the branch with sign(x) = side.
// Step (ii): the face D is moved by the CAPD C0 Poincare map, crossing direction PlusMinus for z - zsec,
//   nret times; on each returned box: x*y - beta*zsec < 0 (transversality) and the sign of y - x.
//
// usage: capd_itinerary rho_lo rho_hi zsec order delta etas etaz q nret settype side pattern
//   settype: rect2 | horect2 ; side: +1 | -1 ; pattern: string over {R,L,?}, R: y<x, L: y>x, ?: no test
// exit code 0 iff block check passes, all nret returns computed, all transversality checks pass and
// the pattern is matched; prints CERTIFIED or NOT CERTIFIED with the first failure.
#include <iostream>
#include <cstdlib>
#include <string>
#include "capd/capdlib.h"
using namespace std;
using namespace capd;

static interval RHO, BETA, SIGMA(10.0);

int main(int argc, char* argv[]) {
  if (argc != 13) { cerr << "usage: rho_lo rho_hi zsec order delta etas etaz q nret settype side pattern\n"; return 2; }
  cout.precision(17);
  RHO = interval(atof(argv[1]), atof(argv[2]));
  BETA = interval(8.0) / interval(3.0);
  interval ZSEC(atof(argv[3]));
  int order = atoi(argv[4]);
  interval delta(atof(argv[5])), etas(atof(argv[6])), etaz(atof(argv[7])), q(atof(argv[8]));
  int nret = atoi(argv[9]);
  string settype = argv[10];
  int side = atoi(argv[11]);
  string pattern = argv[12];
  cout << "rho=" << RHO << " beta=" << BETA << " zsec=" << ZSEC << " order=" << order << " delta=" << delta
       << " etas=" << etas << " etaz=" << etaz << " q=" << q << " nret=" << nret << " set=" << settype
       << " side=" << side << " pattern=" << pattern << endl;

  // ---------------- step (i): isolating block and cone condition ----------------
  // approximate eigenvector slopes (doubles); exactness is not needed, the checks are interval checks
  double rmid = (atof(argv[1]) + atof(argv[2])) / 2;
  double T = sqrt(121.0 + 40.0 * (rmid - 1.0));
  double a0 = (9.0 + T) / 20.0, b0 = (9.0 - T) / 20.0;  // (lambda+sigma)/sigma for lambda = (-11 +- T)/2
  IMatrix P(2, 2), Pinv(2, 2), M(2, 2);
  P[0][0] = 1; P[0][1] = 1; P[1][0] = a0; P[1][1] = b0;
  interval det = interval(b0) - interval(a0);
  Pinv[0][0] = interval(b0) / det; Pinv[0][1] = interval(-1.0) / det;
  Pinv[1][0] = -interval(a0) / det; Pinv[1][1] = interval(1.0) / det;
  M[0][0] = -SIGMA; M[0][1] = SIGMA; M[1][0] = RHO; M[1][1] = -1;
  IMatrix L = Pinv * M * P;
  cout << "L = Pinv*M*P = " << L << endl;

  // field in block coordinates: G(u,s,z)
  auto G = [&](interval u, interval s, interval z, int comp) -> interval {
    interval x = u + s;
    interval y = interval(a0) * u + interval(b0) * s;
    interval w = -x * z;  // nonlinear part of y'
    if (comp == 0) return L[0][0] * u + L[0][1] * s + Pinv[0][1] * w;
    if (comp == 1) return L[1][0] * u + L[1][1] * s + Pinv[1][1] * w;
    return -BETA * z + x * y;
  };
  interval U(-delta.rightBound(), delta.rightBound()), S(-etas.rightBound(), etas.rightBound()),
      Z(-etaz.rightBound(), etaz.rightBound());
  bool blockok = true;
  interval v;
  v = G(U, etas, Z, 1);  cout << "s' on s=+etas: " << v << endl; blockok &= (v < 0.0);
  v = G(U, -etas, Z, 1); cout << "s' on s=-etas: " << v << endl; blockok &= (v > 0.0);
  v = G(U, S, etaz, 2);  cout << "z' on z=+etaz: " << v << endl; blockok &= (v < 0.0);
  v = G(U, S, -etaz, 2); cout << "z' on z=-etaz: " << v << endl; blockok &= (v > 0.0);
  v = G(delta, S, Z, 0); cout << "u' on u=+delta: " << v << endl; blockok &= (v > 0.0);
  v = G(-delta, S, Z, 0); cout << "u' on u=-delta: " << v << endl; blockok &= (v < 0.0);
  // interval Jacobian of G over B: DG = Tinv * DF(X) * T, T = blockdiag(P,1)
  IMatrix Tm(3, 3), Tinv(3, 3), DF(3, 3);
  for (int i = 0; i < 2; ++i) for (int j = 0; j < 2; ++j) { Tm[i][j] = P[i][j]; Tinv[i][j] = Pinv[i][j]; }
  Tm[2][2] = 1; Tinv[2][2] = 1;
  interval X = U + S, Y = interval(a0) * U + interval(b0) * S;
  DF[0][0] = -SIGMA; DF[0][1] = SIGMA; DF[0][2] = 0;
  DF[1][0] = RHO - Z; DF[1][1] = -1; DF[1][2] = -X;
  DF[2][0] = Y; DF[2][1] = X; DF[2][2] = -BETA;
  IMatrix A = Tinv * DF * Tm;
  IMatrix Q(3, 3); Q[0][0] = 1; Q[1][1] = -q; Q[2][2] = -q;
  IMatrix C = Q * A + transpose(A) * Q;
  cout << "QA+A^TQ = " << C << endl;
  for (int i = 0; i < 3; ++i) {
    interval off(0.0);
    for (int j = 0; j < 3; ++j) if (j != i) off += abs(C[i][j]);
    interval marg = C[i][i] - off;
    cout << "Gershgorin row " << i << ": " << marg << endl;
    blockok &= (marg > 0.0);
  }
  blockok &= (q >= 1.0);
  cout << "BLOCK " << (blockok ? "OK" : "FAILED") << endl;
  if (!blockok) { cout << "NOT CERTIFIED: block check failed" << endl; return 1; }

  // initial set: face D = {u = side*delta, |s|<=etas, |z|<=etaz} as  xbar + C r0
  IVector xbar(3), r0(3);
  interval ud = interval(side) * delta;
  xbar[0] = ud; xbar[1] = interval(a0) * ud; xbar[2] = 0;
  IMatrix Cm(3, 3);
  Cm[0][0] = 1; Cm[1][0] = a0;                  // u direction (r0 = 0)
  Cm[0][1] = 1; Cm[1][1] = b0;                  // s direction
  Cm[2][2] = 1;                                 // z direction
  r0[0] = 0; r0[1] = S; r0[2] = Z;
  IVector hullD = xbar + Cm * r0;
  cout << "initial face D (hull in x,y,z): " << hullD << endl;

  // ---------------- step (ii): Poincare map ----------------
  IMap vf("par:rho,beta;var:x,y,z;fun:10*(y-x),rho*x-y-x*z,x*y-beta*z;");
  vf.setParameter("rho", RHO);
  vf.setParameter("beta", BETA);
  IOdeSolver solver(vf, order);
  ICoordinateSection section(3, 2, ZSEC);
  IPoincareMap pm(solver, section, poincare::PlusMinus);
  pm.setMaxReturnTime(100.0);  // a return not reached within 100 time units throws: run not certified

  bool ok = true;
  string first_fail;
  try {
    C0Rect2Set s2(xbar, Cm, r0);
    C0HORect2Set sho(xbar, Cm, r0);
    for (int k = 1; k <= nret; ++k) {
      interval rt;
      IVector h = (settype == "rect2") ? pm(s2, rt) : pm(sho, rt);
      interval dz = h[0] * h[1] - BETA * ZSEC;   // z' at a point of the section with coordinates h[0],h[1]
      interval yx = h[1] - h[0];
      char got = (yx > 0.0) ? 'L' : (yx < 0.0) ? 'R' : '?';
      bool tr = (dz < 0.0);
      char want = (k - 1 < (int)pattern.size()) ? pattern[k - 1] : '?';
      bool match = (want == '?') || (want == got);
      cout << "hit " << k << " t=" << rt << " x=" << h[0] << " y=" << h[1] << " z=" << h[2]
           << " y-x=" << yx << " xy-beta*zsec=" << dz << " side=" << got << " want=" << want
           << " width=" << std::max(diam(h[0]).rightBound(), diam(h[1]).rightBound())
           << (tr ? "" : " TRANSVERSALITY-FAIL") << (match ? "" : " PATTERN-FAIL") << endl;
      if (ok && !(tr && match)) {
        ok = false;
        first_fail = "hit " + to_string(k) + (tr ? "" : " transversality") + (match ? "" : " pattern");
      }
    }
  } catch (exception& e) {
    cout << "EXCEPTION: " << e.what() << endl;
    ok = false;
    if (first_fail.empty()) first_fail = "exception before all returns were computed";
  }
  if (ok) { cout << "CERTIFIED" << endl; return 0; }
  cout << "NOT CERTIFIED: first failure at " << first_fail << endl;
  return 1;
}

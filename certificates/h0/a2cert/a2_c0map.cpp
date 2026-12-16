// Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
// a2_c0map.cpp -- C0 Poincare map worker for the (A2) bulk certificate.
// CAPD 6.1.0, filib intervals. Lorenz (10, 28, 8/3), section z = 27, P = first downward crossing
// (IPoincareMap, PlusMinus), the conventions of d_statement/capd_dcert.cpp (engine main: order 20, C0Rect2Set;
// engine alt: order 30, C0HORect2Set).
// usage: a2_c0map <main|alt>; reads lines "id xl xh yl yh" (hex or decimal doubles; the box [xl,xh] x [yl,yh] on z = 27)
// and writes "id OK x_lo x_hi y_lo y_hi" (hex floats, an enclosure of P(box) in x, y) or "id FAIL <reason>".
#include <iostream>
#include <sstream>
#include <string>
#include <cstdio>
#include "capd/capdlib.h"
using namespace std;
using namespace capd;
static const double ZSEC = 27.0;
static string H(double d) { char b[64]; snprintf(b, sizeof b, "%a", d); return b; }
template <class S>
static void loop(int order) {
  interval BETA = interval(8.0) / interval(3.0);
  IMap vf("par:rho,beta;var:x,y,z;fun:10*(y-x),rho*x-y-x*z,x*y-beta*z;");
  vf.setParameter("rho", interval(28.0)); vf.setParameter("beta", BETA);
  IOdeSolver solver(vf, order); ICoordinateSection section(3, 2, interval(ZSEC));
  IPoincareMap pm(solver, section, poincare::PlusMinus); pm.setMaxReturnTime(100.0);
  string line;
  while (getline(cin, line)) {
    istringstream is(line); string id, a, b, c, d; is >> id >> a >> b >> c >> d;
    double xl = strtod(a.c_str(), 0), xh = strtod(b.c_str(), 0), yl = strtod(c.c_str(), 0), yh = strtod(d.c_str(), 0);
    try {
      IVector v(3); v[0] = interval(xl, xh); v[1] = interval(yl, yh); v[2] = interval(ZSEC);
      S s(v); interval rt;
      IVector h = pm(s, rt);
      if (!(h[2] == h[2])) throw runtime_error("nan");
      cout << id << " OK " << H(h[0].leftBound()) << " " << H(h[0].rightBound()) << " " << H(h[1].leftBound()) << " "
           << H(h[1].rightBound()) << endl;
    } catch (exception& e) {
      string m = e.what(); for (auto& ch : m) if (ch == '\n') ch = ' ';
      cout << id << " FAIL " << m.substr(0, 80) << endl;
    }
  }
}
int main(int argc, char* argv[]) {
  cout.precision(17);
  string E = argc > 1 ? argv[1] : "main";
  if (E == "alt") loop<C0HORect2Set>(30); else loop<C0Rect2Set>(20);
  return 0;
}

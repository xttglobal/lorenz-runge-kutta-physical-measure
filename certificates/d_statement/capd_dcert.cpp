// Copyright (c) 2026 XTT. Released under Apache 2.0 license as described in the file LICENSE.
// capd_dcert.cpp -- certificate for statement (D): stages (a), (b), (c) items 1 and 3 (geometric
// parts), (d).  CAPD 6.1.0, interval arithmetic (filib).  Lorenz (10, 28, 8/3), section z = 27, P = first downward
// crossing (IPoincareMap, PlusMinus), S(x, y) = (-x, -y), G = S o P.  The deduction is in the accompanying paper.
//
// usage: capd_dcert <params> <ResultFile> <engine: main|alt> <stage> [stage args]
//   engine main: order 20, C0Rect2Set / C1Rect2Set;  alt: order 30, C0HORect2Set / C1HORect2Set
//   stage a <r> <shift> <pattern>          Krawczyk for F = P + id on X = p~ + shift*r*(1,1) + [-r,r]^2, the
//                                          itinerary X in pattern[0], P(X) in pattern[1], X and P(X) in N; the trace
//                                          and determinant of DG on X.
//   stage b <a> <b> <m> <gamma> <nsub> <sideP>   the h-set B = {|u|<=a, |v|<=b} at p~ in the frame of DG(p~):
//                                          covering G(B) => B, cone condition A^T Q A - m Q > 0 on [DG](B), and
//                                          B in N on side R, P(B) in N on side sideP.
//   stage chain <j> <nbox> <a> <b> <oddside> <outfile>   boxes B_i = [u_i,u_{i+1}] x [-b,b] covering the parameter
//                                          range of D_j (params), each pushed through P^nP; after every P: transversal,
//                                          in N, side oddside after odd k and the other side after even k.
//   stage c <j> <alpha> <H> <nsub> <nsubv> <outfile>  D_j in int N, H_{j+1} in {|u|,|v| <= r_h}, [P] and [DP] on D_j and on
//                                          nsub pieces, [P] in N, the Tucker cells met; writes a JSON record.
//   stage gl <halfwidth>                   control: C1 map on a box straddling Gamma_L (must throw).
//   stage d <center: j|h2beyond|tplus> <alpha> <H> <chainfile> [<chainfile> ...]   the horizontal crossing of D.
// The last output line is CERTIFIED or NOT CERTIFIED: <first failure>.  Exit code 0 iff CERTIFIED.
#include <iostream>
#include <fstream>
#include <sstream>
#include <cstdlib>
#include <cmath>
#include <map>
#include <set>
#include <string>
#include <vector>
#include <functional>
#include "capd/capdlib.h"
using namespace std;
using namespace capd;

static interval BETA;  // set in main (no static initialisation of filib intervals)
static const double ZSEC = 27.0;

// ---------------------------------------------------------------- parameters
struct DRec { int j; interval hx, hy; double cx, cy, fu[2], fs[2], slo, shi; };
struct Params {
  double p[2], eu[2], es[2]; int nP = 15;
  std::map<int, DRec> D; std::map<string, DRec> C; double gl[2];
};
static Params readParams(const string& fn) {
  Params P; ifstream in(fn); string line;
  if (!in) throw runtime_error("cannot open params " + fn);
  while (getline(in, line)) {
    if (line.empty() || line[0] == '#') continue;
    istringstream s(line); string k; s >> k;
    if (k == "p") s >> P.p[0] >> P.p[1];
    else if (k == "Beu") s >> P.eu[0] >> P.eu[1];
    else if (k == "Bes") s >> P.es[0] >> P.es[1];
    else if (k == "nP") s >> P.nP;
    else if (k == "D") {
      DRec d; string a, b, c, e; s >> d.j >> a >> b >> c >> e;
      // log endpoints are printed with 17 digits; widen by 1e-13 as hits_in_N.py does
      d.hx = interval(atof(a.c_str()) - 1e-13, atof(b.c_str()) + 1e-13);
      d.hy = interval(atof(c.c_str()) - 1e-13, atof(e.c_str()) + 1e-13);
      s >> d.cx >> d.cy >> d.fu[0] >> d.fu[1] >> d.fs[0] >> d.fs[1] >> d.slo >> d.shi;
      P.D[d.j] = d;
    } else if (k == "C") {
      DRec d; string name; s >> name >> d.cx >> d.cy >> d.fu[0] >> d.fu[1] >> d.fs[0] >> d.fs[1];
      d.j = -1; P.C[name] = d;
    } else if (k == "GL") s >> P.gl[0] >> P.gl[1];
  }
  return P;
}

// ---------------------------------------------------------------- Tucker's N, closed-cell test (port of hits_in_N.py)
static set<pair<long, long>> RAW;  // lines of ResultFile (u, v); N = RAW and its image (u,v) -> (-u,-v)
static void loadCells(const string& fn) {
  ifstream in(fn); string line; if (!in) throw runtime_error("cannot open ResultFile");
  while (getline(in, line)) {
    istringstream s(line); long u, v, sc; if (!(s >> u >> v >> sc)) continue;
    if (sc != 8 || u % 2 == 0 || v % 2 == 0) throw runtime_error("ResultFile format");
    RAW.insert({u, v});
  }
}
static interval T1201, K2, K3;  // set in main
static vector<long> oddCentres(interval I) {
  double a = I.leftBound(), b = I.rightBound();
  long lo = (long)floor((a - 1) / 2) * 2 + 1 - 2, hi = (long)ceil((b + 1) / 2) * 2 + 1 + 2;
  vector<long> out;
  for (long c = lo; c <= hi; c += 2)
    if (interval(c + 1) >= interval(a) && interval(c - 1) <= interval(b)) out.push_back(c);  // closed cells
  return out;
}
// cells met by the box (x, y); sign +1 if the cell is a line of ResultFile, -1 if it is the S-image of one, 0 if neither
struct Cell { long u, v; int sgn; };
static vector<Cell> cellsMet(interval x, interval y) {
  interval x1 = (y - K3 * x) / (K2 - K3), x2 = x - x1;
  vector<long> U = oddCentres(interval(256) * x1), V = oddCentres(interval(256) * x2);
  vector<Cell> out;
  for (long u : U) for (long v : V) {
    int s = RAW.count({u, v}) ? 1 : (RAW.count({-u, -v}) ? -1 : 0);
    out.push_back({u, v, s});
  }
  if (out.empty()) throw runtime_error("empty cell list");  // all([]) is True: never accept an empty list
  return out;
}
static bool inN(interval x, interval y) {
  for (auto& c : cellsMet(x, y)) if (c.sgn == 0) return false;
  return true;
}
static char sideOf(interval x, interval y) { interval d = y - x; return d > 0.0 ? 'L' : (d < 0.0 ? 'R' : '?'); }

// ---------------------------------------------------------------- 2x2 interval helpers
struct M2 { interval a, b, c, d; };  // [[a, b], [c, d]]
static M2 frameM(const double e1[2], const double e2[2]) { return {interval(e1[0]), interval(e2[0]), interval(e1[1]), interval(e2[1])}; }
static M2 inv(const M2& m) { interval det = m.a * m.d - m.b * m.c; return {m.d / det, -m.b / det, -m.c / det, m.a / det}; }
static M2 mul(const M2& x, const M2& y) {
  return {x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d, x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d};
}
static void app(const M2& m, interval x, interval y, interval& u, interval& v) { u = m.a * x + m.b * y; v = m.c * x + m.d * y; }
static string I(interval x) { ostringstream o; o.precision(17); o << "[" << x.leftBound() << ", " << x.rightBound() << "]"; return o.str(); }
static string J(interval x) { ostringstream o; o.precision(17); o << "[" << x.leftBound() << ", " << x.rightBound() << "]"; return o.str(); }
static double R(interval x) { return std::max(fabs(x.leftBound()), fabs(x.rightBound())); }
// the n + 1 endpoints of n pieces of [lo, hi], each computed once, so that piece i is [e[i], e[i+1]] and consecutive
// pieces share an endpoint; covers() checks e[0] = lo, e[n] = hi and e[i] <= e[i+1], i.e. that the pieces cover [lo, hi]
static vector<double> edges(double lo, double hi, int n) {
  vector<double> e(n + 1);
  for (int i = 0; i <= n; ++i) e[i] = lo + (hi - lo) * i / n;
  e[0] = lo; e[n] = hi;
  return e;
}
static bool covers(const vector<double>& e, double lo, double hi) {
  bool ok = e.size() >= 2 && e.front() == lo && e.back() == hi;
  for (size_t i = 0; i + 1 < e.size(); ++i) ok = ok && e[i] <= e[i + 1];
  return ok;
}

// ---------------------------------------------------------------- engine
struct Engine {
  IMap vf; IOdeSolver solver; ICoordinateSection section; IPoincareMap pm; string kind;
  Engine(int order, const string& k)
      : vf("par:rho,beta;var:x,y,z;fun:10*(y-x),rho*x-y-x*z,x*y-beta*z;"), solver(vf, order), section(3, 2, interval(ZSEC)),
        pm(solver, section, poincare::PlusMinus), kind(k) {
    vf.setParameter("rho", interval(28.0)); vf.setParameter("beta", BETA);
    pm.setMaxReturnTime(100.0);
  }
};
// the set c + T*(U, V) on z = 27 as (x, C, r0)
static void setData(double cx, double cy, const double e1[2], const double e2[2], interval U, interval V,
                    IVector& x, IMatrix& Cm, IVector& r0) {
  x = IVector(3); Cm = IMatrix(3, 3); r0 = IVector(3);
  x[0] = cx; x[1] = cy; x[2] = ZSEC;
  Cm[0][0] = e1[0]; Cm[1][0] = e1[1]; Cm[0][1] = e2[0]; Cm[1][1] = e2[1]; Cm[2][2] = 1;
  r0[0] = U; r0[1] = V; r0[2] = 0;
}
// C0 image after n returns; each returned box is passed to cb(k, box, rt); returns the last box
template <class S>
static IVector c0Map(Engine& E, double cx, double cy, const double e1[2], const double e2[2], interval U, interval V, int n,
                     const std::function<void(int, const IVector&, interval)>& cb) {
  IVector x, r0; IMatrix Cm; setData(cx, cy, e1, e2, U, V, x, Cm, r0);
  S s(x, Cm, r0); IVector h; interval rt;
  for (int k = 1; k <= n; ++k) { h = E.pm(s, rt); cb(k, h, rt); }
  return h;
}
template <class S>
static IVector c1Map(Engine& E, double cx, double cy, const double e1[2], const double e2[2], interval U, interval V, M2& DP,
                     interval& rt) {
  IVector x, r0; IMatrix Cm; setData(cx, cy, e1, e2, U, V, x, Cm, r0);
  S s(x, Cm, r0); IMatrix mon(3, 3);
  IVector h = E.pm(s, mon, rt);
  IMatrix D = E.pm.computeDP(h, mon, rt);
  DP = {D[0][0], D[0][1], D[1][0], D[1][1]};
  return h;
}
static interval hullOf(double c, const double e1, const double e2, interval U, interval V) { return interval(c) + interval(e1) * U + interval(e2) * V; }

// ---------------------------------------------------------------- stages
static string FAIL;
static void fail(const string& s) { cout << "FAIL: " << s << endl; if (FAIL.empty()) FAIL = s; }

template <class S0, class S1>
static void stageA(Engine& E, Params& P, double r, double shift, const string& pat) {
  double c[2] = {P.p[0] + shift * r, P.p[1] + shift * r};
  const double ex[2] = {1, 0}, ey[2] = {0, 1};
  interval Rr(-r, r);
  interval X0 = interval(c[0]) + Rr, X1 = interval(c[1]) + Rr;
  // [F](c): C0 map of the point c
  IVector Pc = c0Map<S0>(E, c[0], c[1], ex, ey, interval(0), interval(0), 1, [](int, const IVector&, interval) {});
  interval F0 = Pc[0] + c[0], F1 = Pc[1] + c[1];
  // [DF](X) = [DP](X) + I
  M2 DP; interval rt;
  IVector PX = c1Map<S1>(E, c[0], c[1], ex, ey, Rr, Rr, DP, rt);
  cout << "[P](c) = " << I(Pc[0]) << " " << I(Pc[1]) << "   [F](c) = " << I(F0) << " " << I(F1) << endl;
  cout << "[P](X) = " << I(PX[0]) << " " << I(PX[1]) << " t=" << I(rt) << endl;
  cout << "[DP](X) = [[" << I(DP.a) << ", " << I(DP.b) << "], [" << I(DP.c) << ", " << I(DP.d) << "]]" << endl;
  // C = inverse of mid(DF), in doubles (any matrix is admissible in Krawczyk)
  double a = DP.a.mid().leftBound() + 1, b = DP.b.mid().leftBound(), cc = DP.c.mid().leftBound(), d = DP.d.mid().leftBound() + 1;
  double det = a * d - b * cc;
  M2 Cinv = {interval(d / det), interval(-b / det), interval(-cc / det), interval(a / det)};
  M2 DF = {DP.a + 1.0, DP.b, DP.c, DP.d + 1.0};
  M2 CDF = mul(Cinv, DF);
  M2 IMC = {interval(1.0) - CDF.a, -CDF.b, -CDF.c, interval(1.0) - CDF.d};
  interval cf0, cf1, m0, m1; app(Cinv, F0, F1, cf0, cf1); app(IMC, X0 - c[0], X1 - c[1], m0, m1);
  interval K0 = interval(c[0]) - cf0 + m0, K1 = interval(c[1]) - cf1 + m1;
  bool kin = subsetInterior(K0, X0) && subsetInterior(K1, X1);
  cout << "K(X) = " << I(K0) << " " << I(K1) << "   X = " << I(X0) << " " << I(X1) << "   K in int X: " << kin << endl;
  cout << "  margins (left, right) x: " << (K0.leftBound() - X0.leftBound()) << " " << (X0.rightBound() - K0.rightBound())
       << "  y: " << (K1.leftBound() - X1.leftBound()) << " " << (X1.rightBound() - K1.rightBound()) << endl;
  if (!kin) fail("krawczyk");
  // itinerary and N
  char s0 = sideOf(X0, X1), s1 = sideOf(PX[0], PX[1]);
  bool n0 = inN(X0, X1), n1 = inN(PX[0], PX[1]);
  interval dz = PX[0] * PX[1] - BETA * ZSEC;
  cout << "X: side " << s0 << " in N " << n0 << "   P(X): side " << s1 << " in N " << n1 << " xy-72 " << I(dz) << endl;
  if (s0 != pat[0]) fail("itinerary box 0");
  if (s1 != pat[1]) fail("itinerary box 1");
  if (!n0 || !n1) fail("N");
  if (!(dz < 0.0)) fail("transversality");
  // hyperbolicity of DG = -DP on X
  interval tr = -(DP.a + DP.d), dt = DP.a * DP.d - DP.b * DP.c;  // det(-DP) = det(DP) in dimension 2
  cout << "tr DG(X) = " << I(tr) << "  det DG(X) = " << I(dt) << endl;
  if (!(tr >= interval(-2.172) && tr <= interval(-2.170))) fail("trace");
  if (!(abs(dt) < interval(3e-5))) fail("det");
  // eigenvalues: lambda = (tr -+ sqrt(tr^2 - 4 det))/2
  interval disc = tr * tr - interval(4.0) * dt;
  if (disc > 0.0) {
    interval sq = sqrt(disc), lu = (tr - sq) / 2.0, ls = (tr + sq) / 2.0;
    cout << "lambda_u in " << I(lu) << "  lambda_s in " << I(ls) << endl;
    if (!(lu > interval(-2.18) && lu < interval(-2.16) && abs(ls) < interval(1e-4))) fail("eigenvalues");
  } else fail("discriminant");
}

template <class S0, class S1>
static void stageB(Engine& E, Params& P, double a, double b, double m, double gamma, int nsub, char sideP) {
  M2 T = frameM(P.eu, P.es), Ti = inv(T);
  interval A_(-a, a), B_(-b, b);
  auto uvG = [&](const IVector& h, interval& u, interval& v) {  // coordinates of G(w) = -P(w)
    app(Ti, -h[0] - P.p[0], -h[1] - P.p[1], u, v);
  };
  // the pieces U_i = [eu[i], eu[i+1]] of [-a, a]
  const vector<double> eu = edges(-a, a, nsub);
  cout << "pieces U of [-a, a]: " << nsub << ", shared endpoints, cover [-a, a]: " << covers(eu, -a, a) << endl;
  if (!covers(eu, -a, a)) fail("pieces U do not cover [-a, a]");
  // B in N, side R
  {
    bool ok = true;
    for (int i = 0; i < nsub; ++i) {
      interval U(eu[i], eu[i + 1]);
      interval x = hullOf(P.p[0], P.eu[0], P.es[0], U, B_), y = hullOf(P.p[1], P.eu[1], P.es[1], U, B_);
      ok &= inN(x, y) && sideOf(x, y) == 'R';
    }
    cout << "B in N and in {y<x}: " << ok << endl; if (!ok) fail("B not in N_R");
  }
  // cone condition on [DG](B)
  M2 DP; interval rt;
  IVector PB = c1Map<S1>(E, P.p[0], P.p[1], P.eu, P.es, A_, B_, DP, rt);
  M2 DG = {-DP.a, -DP.b, -DP.c, -DP.d};
  M2 A = mul(Ti, mul(DG, T));
  interval q2 = interval(1.0) / (interval(gamma) * interval(gamma));
  // A^T Q A with Q = diag(1, -q2)
  interval M00 = A.a * A.a - q2 * A.c * A.c - interval(m);
  interval M11 = A.b * A.b - q2 * A.d * A.d + interval(m) * q2;
  interval M01 = A.a * A.b - q2 * A.c * A.d;
  interval detM = M00 * M11 - sqr(M01);
  cout << "[DG](B) in frame = [[" << I(A.a) << ", " << I(A.b) << "], [" << I(A.c) << ", " << I(A.d) << "]]" << endl;
  cout << "A^T Q A - m Q: M00 " << I(M00) << " M11 " << I(M11) << " M01 " << I(M01) << " det " << I(detM) << endl;
  if (!(M00 > 0.0 && detM > 0.0)) fail("cone condition");
  if (!(m > 1.0)) fail("m <= 1");
  // covering: edges u = +-a, and the image of all of B in |v| < b, and the middle segment u = 0 inside int B
  interval u, v;
  // covering factor: 1.5 in the certificate; DCERT_COVER_FACTOR (control only) raises it above |lambda_u| = 2.17
  const double cf = getenv("DCERT_COVER_FACTOR") ? atof(getenv("DCERT_COVER_FACTOR")) : 1.5;
  cout << "covering factor " << cf << endl;
  IVector hp = c0Map<S0>(E, P.p[0], P.p[1], P.eu, P.es, interval(a), B_, 1, [](int, const IVector&, interval) {});
  uvG(hp, u, v); cout << "G(E+) u " << I(u) << " v " << I(v) << endl;
  if (!(u < interval(-cf * a))) fail("covering E+");
  IVector hm = c0Map<S0>(E, P.p[0], P.p[1], P.eu, P.es, interval(-a), B_, 1, [](int, const IVector&, interval) {});
  uvG(hm, u, v); cout << "G(E-) u " << I(u) << " v " << I(v) << endl;
  if (!(u > interval(cf * a))) fail("covering E-");
  IVector h0 = c0Map<S0>(E, P.p[0], P.p[1], P.eu, P.es, interval(0), B_, 1, [](int, const IVector&, interval) {});
  uvG(h0, u, v); cout << "G(E0) u " << I(u) << " v " << I(v) << endl;
  if (!(abs(u) < interval(a) && abs(v) < interval(b))) fail("covering E0 not in int B");
  double vmax = 0;
  bool sides = true;
  for (int i = 0; i < nsub; ++i) {
    interval U(eu[i], eu[i + 1]);
    IVector h = c0Map<S0>(E, P.p[0], P.p[1], P.eu, P.es, U, B_, 1, [](int, const IVector&, interval) {});
    // v(G(piece)) by the mean-value form along u (the xy hull of a long thin image is useless in v):
    // G(u, v) = G(uc, v) + int_0^1 DG(uc + t(u - uc), v) dt (u - uc, 0), and the segment lies in the piece.
    double uc = (U.leftBound() + U.rightBound()) / 2;
    IVector hc = c0Map<S0>(E, P.p[0], P.p[1], P.eu, P.es, interval(uc), B_, 1, [](int, const IVector&, interval) {});
    interval uc_, vc_; uvG(hc, uc_, vc_);
    M2 DPi; interval rti;
    c1Map<S1>(E, P.p[0], P.p[1], P.eu, P.es, U, B_, DPi, rti);
    M2 Ai = mul(Ti, mul(M2{-DPi.a, -DPi.b, -DPi.c, -DPi.d}, T));
    v = vc_ + Ai.c * (U - interval(uc));
    vmax = std::max(vmax, R(v));
    interval dz = h[0] * h[1] - BETA * ZSEC;
    sides &= (sideOf(h[0], h[1]) == sideP) && inN(h[0], h[1]) && (dz < 0.0);
  }
  cout << "max |v| over G(B) pieces: " << vmax << "  (b = " << b << ")" << endl;
  if (!(vmax < b)) fail("covering v(G(B)) not in (-b,b)");
  cout << "P(B) pieces: side " << sideP << ", in N, transversal: " << sides << endl;
  if (!sides) fail("side of P(B)");
}

template <class S0>
static void stageChain(Engine& E, Params& P, int j, int nbox, double a, double b, char odd, const string& out) {
  DRec& d = P.D.at(j);
  char even = odd == 'L' ? 'R' : 'L';
  if (!(d.slo >= -a && d.shi <= a)) fail("chain range not in B");
  ofstream of(out); of.precision(17);
  of << "# chain j=" << j << " nbox=" << nbox << " nP=" << P.nP << " s in [" << d.slo << ", " << d.shi << "] b=" << b << "\n";
  interval B_(-b, b);
  double maxw = 0;
  long nfail = 0;
  const vector<double> es = edges(d.slo, d.shi, nbox);
  cout << "chain intervals: " << nbox << ", shared endpoints, cover [s_lo, s_hi]: " << covers(es, d.slo, d.shi) << endl;
  if (!covers(es, d.slo, d.shi)) fail("chain intervals do not cover [s_lo, s_hi]");
  for (int i = 0; i < nbox; ++i) {
    double u0 = es[i], u1 = es[i + 1];
    interval U(u0, u1);
    interval x0 = hullOf(P.p[0], P.eu[0], P.es[0], U, B_), y0 = hullOf(P.p[1], P.eu[1], P.es[1], U, B_);
    bool ok = inN(x0, y0) && sideOf(x0, y0) == 'R';
    if (!ok) { fail("chain box " + to_string(i) + " initial not in N_R"); }
    string firstbad;
    try {
      IVector h = c0Map<S0>(E, P.p[0], P.p[1], P.eu, P.es, U, B_, P.nP, [&](int k, const IVector& h, interval rt) {
        interval dz = h[0] * h[1] - BETA * ZSEC;
        char want = (k % 2) ? odd : even, got = sideOf(h[0], h[1]);
        bool n = inN(h[0], h[1]);
        if (firstbad.empty() && !(dz < 0.0)) firstbad = "step " + to_string(k) + " transversality";
        if (firstbad.empty() && got != want) firstbad = "step " + to_string(k) + " side";
        if (firstbad.empty() && !n) firstbad = "step " + to_string(k) + " not in N";
        of << "S " << i << " " << k << " " << h[0].leftBound() << " " << h[0].rightBound() << " " << h[1].leftBound() << " "
           << h[1].rightBound() << " " << rt.leftBound() << " " << rt.rightBound() << "\n";
      });
      maxw = std::max(maxw, std::max(diam(h[0]).rightBound(), diam(h[1]).rightBound()));
      of << "F " << i << " " << u0 << " " << u1 << " " << h[0].leftBound() << " " << h[0].rightBound() << " " << h[1].leftBound()
         << " " << h[1].rightBound() << "\n";
    } catch (exception& e) {
      firstbad = string("exception: ") + e.what();
    }
    if (!firstbad.empty()) { ++nfail; fail("chain box " + to_string(i) + " " + firstbad); if (nfail > 3) break; }
  }
  cout << "chain j=" << j << ": " << nbox << " boxes, widest final box " << maxw << endl;
}

template <class S1>
static void stageC(Engine& E, Params& P, int j, double alpha, double H, int nsub, int nsubv, const string& out) {
  DRec& d = P.D.at(j);
  M2 T = frameM(d.fu, d.fs), Ti = inv(T);
  // 1. D_j in int N: grid of pieces, each hull widened by eps, closed-cell test
  const double eps = 1e-6; int gu = 40, gv = 20; bool din = true;
  const vector<double> gU = edges(-alpha, alpha, gu), gV = edges(-H, H, gv);
  bool gcov = covers(gU, -alpha, alpha) && covers(gV, -H, H);
  cout << "grid " << gu << " x " << gv << " of D_" << j << ": shared endpoints, covers D_" << j << ": " << gcov << endl;
  if (!gcov) fail("grid does not cover D");
  for (int a = 0; a < gu; ++a) for (int b = 0; b < gv; ++b) {
    interval U(gU[a], gU[a + 1]), V(gV[b], gV[b + 1]);
    interval x = hullOf(d.cx, d.fu[0], d.fs[0], U, V) + interval(-eps, eps), y = hullOf(d.cy, d.fu[1], d.fs[1], U, V) + interval(-eps, eps);
    din &= inN(x, y);
  }
  cout << "D_" << j << " (eps-neighbourhood) in N: " << din << endl; if (!din) fail("D not in int N");
  // H_{j+1} in the frame
  interval hu, hv; app(Ti, d.hx - d.cx, d.hy - d.cy, hu, hv);
  double rh = std::max(R(hu), R(hv));
  cout << "H_" << j + 1 << " in frame: u " << I(hu) << " v " << I(hv) << "  r_h = " << rh << endl;
  if (!(rh <= 1e-7)) fail("r_h");
  // kappa bound for alpha > r_h + kappa (H + r_h)
  interval kmax = (interval(alpha) - interval(rh)) / (interval(H) + interval(rh));
  cout << "kappa must be < " << I(kmax) << endl;
  // [P], [DP] on D_j and on nsub pieces along u
  ofstream of(out); of.precision(17);
  of << "{\"j\": " << j << ", \"leaf_of\": \"h" << j + 1 << "\", \"center\": [" << d.cx << ", " << d.cy << "], \"e_u\": [" << d.fu[0]
     << ", " << d.fu[1] << "], \"e_s\": [" << d.fs[0] << ", " << d.fs[1] << "], \"alpha\": " << alpha << ", \"H\": " << H
     << ", \"r_h\": " << rh << ", \"kappa_max\": " << J(kmax) << ", \"engine\": \"" << E.kind << "\",\n \"pieces\": [";
  // pieces: piece -1 is all of D_j (its hull is reported, not used); pieces 0 .. nsub*nsubv-1 form a grid whose union is D_j
  const vector<double> qU = edges(-alpha, alpha, nsub), qV = edges(-H, H, nsubv);
  bool qcov = covers(qU, -alpha, alpha) && covers(qV, -H, H);
  cout << "pieces Q: " << nsub << " x " << nsubv << ", shared endpoints, cover D_" << j << ": " << qcov << endl;
  if (!qcov) fail("pieces Q do not cover D");
  for (int i = -1; i < nsub * nsubv; ++i) {
    int iu = i < 0 ? 0 : i / nsubv, iv = i < 0 ? 0 : i % nsubv;
    interval U = (i < 0) ? interval(-alpha, alpha) : interval(qU[iu], qU[iu + 1]);
    interval V = (i < 0) ? interval(-H, H) : interval(qV[iv], qV[iv + 1]);
    M2 DP; interval rt;
    IVector h = c1Map<S1>(E, d.cx, d.cy, d.fu, d.fs, U, V, DP, rt);
    interval dz = h[0] * h[1] - BETA * ZSEC, det = DP.a * DP.d - DP.b * DP.c;
    vector<Cell> cl = cellsMet(h[0], h[1]);
    bool pin = true; for (auto& c : cl) pin &= (c.sgn != 0);
    char sd = sideOf(h[0], h[1]);
    cout << (i < 0 ? "whole D" : "piece " + to_string(i)) << " u " << I(U) << " v " << I(V) << ": [P] x " << I(h[0]) << " y " << I(h[1])
         << " side " << sd << " in N " << pin << " cells " << cl.size() << " xy-72 " << I(dz) << " det[DP] " << I(det) << endl;
    cout << "   [DP] = [[" << I(DP.a) << ", " << I(DP.b) << "], [" << I(DP.c) << ", " << I(DP.d) << "]]" << endl;
    // det DP(w) = exp(div f * tau(w)) * zdot(w) / zdot(P w), div f = -(10 + 1 + 8/3) (Liouville; z-component of the field
    // at both ends): an enclosure of the determinant of every true DP(w), w in the piece, without the hull's dependency loss.
    interval x0 = hullOf(d.cx, d.fu[0], d.fs[0], U, V), y0 = hullOf(d.cy, d.fu[1], d.fs[1], U, V);
    interval dz0 = x0 * y0 - BETA * ZSEC;
    interval detL = exp(-(interval(11.0) + BETA) * rt) * dz0 / dz;
    cout << "   det DP(w) over the piece (Liouville): " << I(detL) << "   start xy-72 " << I(dz0) << endl;
    if (i >= 0 && !pin) fail("[P](D piece) not in N");
    if (!(dz < 0.0) || !(dz0 < 0.0)) fail("[P](D) transversality");
    if (!(detL > 0.0)) fail("Liouville det not > 0");
    of << (i < 0 ? "\n  " : ",\n  ") << "{\"piece\": " << i << ", \"u\": " << J(U) << ", \"v\": " << J(V)
       << ", \"P\": [" << J(h[0]) << ", " << J(h[1]) << "], \"return_time\": " << J(rt) << ", \"side_of_P\": \"" << sd << "\""
       << ", \"P_in_N\": " << (pin ? "true" : "false") << ", \"det_hull\": " << J(det) << ", \"det_liouville\": " << J(detL)
       << ",\n   \"DP\": [[" << J(DP.a) << ", " << J(DP.b) << "], [" << J(DP.c) << ", " << J(DP.d) << "]],\n   \"cells\": [";
    for (size_t q = 0; q < cl.size(); ++q) of << (q ? ", " : "") << "[" << cl[q].u << ", " << cl[q].v << ", " << cl[q].sgn << "]";
    of << "]";
    if (i < 0) {  // float image directions A (kappa e_u +- e_s), A = mid [DP](D_j)
      double A00 = DP.a.mid().leftBound(), A01 = DP.b.mid().leftBound(), A10 = DP.c.mid().leftBound(), A11 = DP.d.mid().leftBound();
      of << ",\n   \"image_dirs_float\": [";
      double ks[] = {0.0, 1e-3, 1e-2, 0.1, 1.0, 1.9};
      for (int q = 0; q < 6; ++q) for (int sg = 1; sg >= -1; sg -= 2) {
        double wx = ks[q] * d.fu[0] + sg * d.fs[0], wy = ks[q] * d.fu[1] + sg * d.fs[1];
        double ix = A00 * wx + A01 * wy, iy = A10 * wx + A11 * wy, nn = hypot(ix, iy);
        of << ((q || sg < 1) ? ", " : "") << "{\"kappa\": " << ks[q] << ", \"sign\": " << sg << ", \"image\": [" << ix << ", " << iy
           << "], \"unit\": [" << ix / nn << ", " << iy / nn << "]}";
        cout << "   kappa " << ks[q] << " sign " << sg << ": A(kappa e_u + sign e_s) = (" << ix << ", " << iy << ") unit ("
             << ix / nn << ", " << iy / nn << ")" << endl;
      }
      of << "]";
    }
    of << "}";
  }
  of << "\n ]}\n";
}

template <class S1>
static void stageGL(Engine& E, Params& P, double hw) {
  const double ex[2] = {1, 0}, ey[2] = {0, 1};
  M2 DP; interval rt;
  try {
    IVector h = c1Map<S1>(E, P.gl[0], P.gl[1], ex, ey, interval(-hw, hw), interval(-hw, hw), DP, rt);
    cout << "Gamma_L box: [P] = " << I(h[0]) << " " << I(h[1]) << " t " << I(rt) << endl;
    interval dz = h[0] * h[1] - BETA * ZSEC;
    bool pin = inN(h[0], h[1]);
    cout << "  in N " << pin << " xy-72 " << I(dz) << endl;
    fail("Gamma_L box returned an enclosure");
  } catch (exception& e) {
    cout << "EXCEPTION: " << e.what() << endl;
    fail("exception (Gamma_L)");
  }
}

static void stageD(Params& P, const string& cname, double alpha, double H, const vector<string>& files) {
  DRec d = isdigit(cname[0]) ? P.D.at(atoi(cname.c_str())) : P.C.at(cname);
  M2 Ti = inv(frameM(d.fu, d.fs));
  bool found = false;
  for (auto& fn : files) {
    ifstream in(fn); string line; vector<pair<interval, interval>> uv;
    while (getline(in, line)) {
      if (line.empty() || line[0] != 'F') continue;
      istringstream s(line); string t; long i; double u0, u1, xl, xh, yl, yh; s >> t >> i >> u0 >> u1 >> xl >> xh >> yl >> yh;
      interval u, v; app(Ti, interval(xl, xh) - d.cx, interval(yl, yh) - d.cy, u, v); uv.push_back({u, v});
    }
    long left = -1, right = -1, slab = 0, slabbad = 0; double vmaxslab = 0;
    for (size_t i = 0; i < uv.size(); ++i) {
      auto& [u, v] = uv[i];
      bool vin = abs(v) < interval(H);
      if (left < 0 && u < interval(-alpha) && vin) left = i;
      if (right < 0 && u > interval(alpha) && vin) right = i;
      if (!(u < interval(-alpha)) && !(u > interval(alpha))) { ++slab; vmaxslab = std::max(vmaxslab, R(v)); if (!vin) ++slabbad; }
    }
    cout << fn << ": " << uv.size() << " boxes; first box in {u<-alpha,|v|<H}: " << left << ", in {u>alpha,|v|<H}: " << right
         << "; boxes meeting the slab: " << slab << ", max |v| there " << vmaxslab << ", of them not in |v|<H: " << slabbad << endl;
    if (uv.empty()) continue;
    // every box between the two end boxes that meets the slab must be in |v| < H (checked over the whole chain)
    if (left >= 0 && right >= 0 && slabbad == 0) found = true;
    else cout << "  this chain: " << ((left < 0 || right < 0) ? "item 1 fails (no box in a side region with |v|<H)" : "")
              << ((left < 0 || right < 0) && slabbad ? "; " : "") << (slabbad ? "item 2 fails (a box meets the slab outside |v|<H)" : "") << endl;
  }
  if (!found) fail("no chain crosses D horizontally");
}

int main(int argc, char* argv[]) {
  cout.precision(17);
  BETA = interval(8.0) / interval(3.0);
  T1201 = sqrt(interval(1201.0)); K2 = (interval(9.0) + T1201) / interval(20.0); K3 = (interval(9.0) - T1201) / interval(20.0);
  if (argc < 5) { cerr << "usage: capd_dcert params ResultFile main|alt stage ...\n"; return 2; }
  Params P = readParams(argv[1]);
  loadCells(argv[2]);
  string eng = argv[3], st = argv[4];
  cout << "params " << argv[1] << " engine " << eng << " stage " << st;
  for (int i = 5; i < argc; ++i) cout << " " << argv[i];
  cout << "  cells " << RAW.size() << endl;
  try {
    if (st == "d") {
      vector<string> f(argv + 8, argv + argc);
      stageD(P, argv[5], atof(argv[6]), atof(argv[7]), f);
    } else {
      bool alt = (eng == "alt");
      Engine E(alt ? 30 : 20, eng);
      if (st == "a") {
        if (alt) stageA<C0HORect2Set, C1HORect2Set>(E, P, atof(argv[5]), atof(argv[6]), argv[7]);
        else stageA<C0Rect2Set, C1Rect2Set>(E, P, atof(argv[5]), atof(argv[6]), argv[7]);
      } else if (st == "b") {
        if (alt) stageB<C0HORect2Set, C1HORect2Set>(E, P, atof(argv[5]), atof(argv[6]), atof(argv[7]), atof(argv[8]), atoi(argv[9]), argv[10][0]);
        else stageB<C0Rect2Set, C1Rect2Set>(E, P, atof(argv[5]), atof(argv[6]), atof(argv[7]), atof(argv[8]), atoi(argv[9]), argv[10][0]);
      } else if (st == "chain") {
        if (alt) stageChain<C0HORect2Set>(E, P, atoi(argv[5]), atoi(argv[6]), atof(argv[7]), atof(argv[8]), argv[9][0], argv[10]);
        else stageChain<C0Rect2Set>(E, P, atoi(argv[5]), atoi(argv[6]), atof(argv[7]), atof(argv[8]), argv[9][0], argv[10]);
      } else if (st == "c") {
        if (alt) stageC<C1HORect2Set>(E, P, atoi(argv[5]), atof(argv[6]), atof(argv[7]), atoi(argv[8]), atoi(argv[9]), argv[10]);
        else stageC<C1Rect2Set>(E, P, atoi(argv[5]), atof(argv[6]), atof(argv[7]), atoi(argv[8]), atoi(argv[9]), argv[10]);
      } else if (st == "gl") {
        if (alt) stageGL<C1HORect2Set>(E, P, atof(argv[5]));
        else stageGL<C1Rect2Set>(E, P, atof(argv[5]));
      } else { cerr << "unknown stage\n"; return 2; }
    }
  } catch (exception& e) {
    cout << "EXCEPTION: " << e.what() << endl;
    fail(string("exception: ") + e.what());
  }
  if (FAIL.empty()) { cout << "CERTIFIED" << endl; return 0; }
  cout << "NOT CERTIFIED: first failure at " << FAIL << endl;
  return 1;
}

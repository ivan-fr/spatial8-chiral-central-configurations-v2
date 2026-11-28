//! Homotopy-free polynomial root certification via `pandsysroots v0.34.0`
//! (simultaneous sweeps of the Pandrosion rectangle step and the law of residues without homotopy)
//! for four spatial 8-body central-configuration subsystems:
//!   1. Square Prism (D_{4h}) & Square Antiprism (D_{4d}) on equal masses (Cube P03 & Global Min P01)
//!   2. Nested Regular Tetrahedra (T_d) on (1,1,1,1, m,m,m,m) (Cube P03 & Nested Tet P53)
//!   3. Hexagon + 2 Axial Poles (C_{6v}) on (1,1,1,1,1,1, m7, m8) (1 <-> 5 cliff & P07/P31/P32)
//!
//! Every certified real solution is independently verified directly against all 24 Cartesian
//! Newtonian 8-body central-configuration equations.

use pandsysroots::{C, Options, Poly, System};
use std::collections::BTreeMap;
use std::f64::consts::PI;
use std::time::Instant;

fn poly_n<const K: usize>(terms: &[([u32; K], f64)]) -> Poly {
    let mut map: BTreeMap<[u32; K], f64> = BTreeMap::new();
    for &(e, v) in terms {
        if v.abs() > 0.0 {
            *map.entry(e).or_insert(0.0) += v;
        }
    }
    let vec: Vec<(Vec<u32>, C)> = map
        .into_iter()
        .filter(|(_, v)| v.abs() > 1e-15)
        .map(|(e, v)| (e.to_vec(), C::new(v, 0.0)))
        .collect();
    Poly::new(K, &vec)
}

fn check_24eq(q: &[[f64; 3]; 8], m: &[f64; 8]) -> (f64, f64) {
    let mtot: f64 = m.iter().sum();
    let mut cm = [0.0; 3];
    for i in 0..8 {
        for d in 0..3 {
            cm[d] += m[i] * q[i][d] / mtot;
        }
    }
    let mut qc = [[0.0; 3]; 8];
    for i in 0..8 {
        for d in 0..3 {
            qc[i][d] = q[i][d] - cm[d];
        }
    }
    let mut g = [[0.0; 3]; 8];
    for i in 0..8 {
        for j in (i + 1)..8 {
            let dx = [qc[i][0] - qc[j][0], qc[i][1] - qc[j][1], qc[i][2] - qc[j][2]];
            let r2 = dx[0] * dx[0] + dx[1] * dx[1] + dx[2] * dx[2];
            if r2 < 1e-10 {
                return (1e9, 0.0);
            }
            let ic = r2.powf(-1.5);
            for d in 0..3 {
                g[i][d] += m[j] * dx[d] * ic;
                g[j][d] -= m[i] * dx[d] * ic;
            }
        }
    }
    let (mut num, mut den) = (0.0, 0.0);
    for i in 0..8 {
        for d in 0..3 {
            num += m[i] * g[i][d] * qc[i][d];
            den += m[i] * qc[i][d] * qc[i][d];
        }
    }
    let lam = num / den;
    let mut err = 0.0f64;
    for i in 0..8 {
        for d in 0..3 {
            err = err.max((g[i][d] - lam * qc[i][d]).abs());
        }
    }
    (err, lam)
}

fn solve_square_prism() {
    // Vars: h, s where s = (2 + 4h^2)^(-1/2)
    // Eq0: 4 h^2 s^2 + 2 s^2 - 1 = 0  (deg 4)
    // Eq1: 4 alpha h^3 - 8 h^3 s^3 - 1 = 0  (deg 6) -> Bezout = 24
    let alpha = 0.25 + 1.0 / 2.0f64.sqrt();
    let p0 = poly_n::<2>(&[([2, 2], 4.0), ([0, 2], 2.0), ([0, 0], -1.0)]);
    let p1 = poly_n::<2>(&[([3, 0], 4.0 * alpha), ([3, 3], -8.0), ([0, 0], -1.0)]);
    let sys = System::new(vec![p0, p1]);
    let mut opts = Options::default();
    opts.retries = 4;
    opts.restarts = 2;
    let t0 = Instant::now();
    let out = pandsysroots::solve(&sys, &opts);
    let dt = t0.elapsed().as_secs_f64();
    let cert = out.balls.iter().filter(|b| b.certified).count();
    let mut reals = Vec::new();
    for b in &out.balls {
        if !b.certified { continue; }
        if !b.center.iter().all(|c| c.im.abs() < b.radius.max(1e-7)) { continue; }
        let (h, s) = (b.center[0].re, b.center[1].re);
        if h > 1e-4 && s > 1e-4 {
            reals.push(h);
        }
    }
    assert_eq!(reals.len(), 1, "Expected unique equal-mass square prism (Regular Cube)");
    let h = reals[0];
    let q = [
        [1.0, 0.0, h], [0.0, 1.0, h], [-1.0, 0.0, h], [0.0, -1.0, h],
        [1.0, 0.0, -h], [0.0, 1.0, -h], [-1.0, 0.0, -h], [0.0, -1.0, -h],
    ];
    let (err, _) = check_24eq(&q, &[1.0; 8]);
    assert!(err < 1e-12, "Cube 24-eq residual too large: {}", err);
    println!(
        "[D4h Prism]     equal mass            | cert={:3}/{:3} | real={} (h={:.10}, Cube P03) | max24err={:.2e} | {:.3}s",
        cert, out.bound, reals.len(), h, err, dt
    );
}

fn solve_square_antiprism() {
    // Vars: w (=4h^2), s1 (=(2-sqrt(2)+w)^(-1/2)), s2 (=(2+sqrt(2)+w)^(-1/2))
    let s2 = 2.0f64.sqrt();
    let alpha = 0.25 + 1.0 / s2;
    let p0 = poly_n::<3>(&[([1, 2, 0], 1.0), ([0, 2, 0], 2.0 - s2), ([0, 0, 0], -1.0)]);
    let p1 = poly_n::<3>(&[([1, 0, 2], 1.0), ([0, 0, 2], 2.0 + s2), ([0, 0, 0], -1.0)]);
    let p2 = poly_n::<3>(&[([0, 0, 0], alpha), ([0, 3, 0], -(2.0 + s2)), ([0, 0, 3], -(2.0 - s2))]);
    let sys = System::new(vec![p0, p1, p2]);
    let mut opts = Options::default();
    opts.retries = 4;
    opts.restarts = 2;
    let t0 = Instant::now();
    let out = pandsysroots::solve(&sys, &opts);
    let dt = t0.elapsed().as_secs_f64();
    let cert = out.balls.iter().filter(|b| b.certified).count();
    let mut reals = Vec::new();
    for b in &out.balls {
        if !b.certified { continue; }
        if !b.center.iter().all(|c| c.im.abs() < b.radius.max(1e-7)) { continue; }
        let (w, a1, a2) = (b.center[0].re, b.center[1].re, b.center[2].re);
        if w > 1e-4 && a1 > 1e-4 && a2 > 1e-4 {
            reals.push((w / 4.0).sqrt());
        }
    }
    assert_eq!(reals.len(), 1, "Expected unique equal-mass square antiprism");
    let h = reals[0];
    let c = (PI / 4.0).cos();
    let q = [
        [1.0, 0.0, h], [0.0, 1.0, h], [-1.0, 0.0, h], [0.0, -1.0, h],
        [c, c, -h], [-c, c, -h], [-c, -c, -h], [c, -c, -h],
    ];
    let (err, _) = check_24eq(&q, &[1.0; 8]);
    assert!(err < 1e-12, "Antiprism 24-eq residual too large: {}", err);
    println!(
        "[D4d Antiprism] equal mass            | cert={:3}/{:3} | real={} (h={:.10}, Min P01)  | max24err={:.2e} | {:.3}s",
        cert, out.bound, reals.len(), h, err, dt
    );
}

fn solve_nested_tetrahedra(m_val: f64, dual: bool, expected_real: usize, label: &str) {
    // Vars: rho, s1 (=(1-rho)^(-1)), s2 (=(3 rho^2 + 2 rho + 3)^(-1/2))
    let c2 = 1.0 / (4.0 * 2.0f64.sqrt());
    let c3 = 1.0 / (3.0 * 3.0f64.sqrt());
    let sgn = if dual { -1.0 } else { 1.0 };
    let p0 = poly_n::<3>(&[([0, 1, 0], 1.0), ([1, 1, 0], -1.0), ([0, 0, 0], -1.0)]);
    let p1 = poly_n::<3>(&[([2, 0, 2], 3.0), ([1, 0, 2], 2.0), ([0, 0, 2], 3.0), ([0, 0, 0], -1.0)]);
    let p2 = poly_n::<3>(&[
        ([3, 0, 0], c2),
        ([3, 2, 0], m_val * c3),
        ([3, 0, 3], 3.0 * m_val - 3.0),
        ([4, 0, 3], m_val),
        ([0, 0, 0], -sgn * m_val * c2),
        ([2, 2, 0], c3),
        ([2, 0, 3], -1.0),
    ]);
    let sys = System::new(vec![p0, p1, p2]);
    let mut opts = Options::default();
    opts.retries = 4;
    opts.restarts = 2;
    let t0 = Instant::now();
    let out = pandsysroots::solve(&sys, &opts);
    let dt = t0.elapsed().as_secs_f64();
    let cert = out.balls.iter().filter(|b| b.certified).count();
    let mut reals = Vec::new();
    let mut max_err = 0.0f64;
    let base = [[1.0, 1.0, 1.0], [1.0, -1.0, -1.0], [-1.0, 1.0, -1.0], [-1.0, -1.0, 1.0]];
    for b in &out.balls {
        if !b.certified { continue; }
        if !b.center.iter().all(|c| c.im.abs() < b.radius.max(1e-7)) { continue; }
        let (rho, s1, s2) = (b.center[0].re, b.center[1].re, b.center[2].re);
        let domain_ok = if dual { rho < -1e-4 } else { rho > 1e-4 && rho < 1.0 - 1e-4 };
        if domain_ok && s1 > 1e-4 && s2 > 1e-4 {
            let mut q = [[0.0; 3]; 8];
            for i in 0..4 {
                q[i] = base[i];
                q[4 + i] = [rho * base[i][0], rho * base[i][1], rho * base[i][2]];
            }
            let masses = [1.0, 1.0, 1.0, 1.0, m_val, m_val, m_val, m_val];
            let (err, _) = check_24eq(&q, &masses);
            if err < 1e-9 {
                max_err = max_err.max(err);
                reals.push(rho);
            }
        }
    }
    assert_eq!(reals.len(), expected_real, "Td {}: expected {}, got {}", label, expected_real, reals.len());
    println!(
        "[T_d {:7}]   m={:<4} ({:14}) | cert={:3}/{:3} | real={} (rho={:+.8}) | max24err={:.2e} | {:.3}s",
        if dual { "dual" } else { "aligned" }, m_val, label,
        cert, out.bound, reals.len(), reals[0], max_err, dt
    );
}

fn solve_c6v(m7: f64, m8: f64, expected_labeled: usize, expected_shapes: usize, label: &str) {
    // Regular unit hexagon (6 unit masses) + 2 axial poles (m7 at z=u, m8 at z=v), u > v.
    // 5-variable low-degree formulation (u, v, s, t, w) where s=(1+u^2)^(-1/2), t=(1+v^2)^(-1/2), w=1/(u-v):
    //   p0: (1 + u^2) s^2 - 1 = 0
    //   p1: (1 + v^2) t^2 - 1 = 0
    //   p2: (u - v) w - 1 = 0
    //   p3: 6 u s^3 - alpha6 u - m8 (u - v) t^3 + m8 w^2 = 0
    //   p4: 6 v t^3 - alpha6 v + m7 (u - v) s^3 - m7 w^2 = 0
    let a6 = 1.25 + 1.0 / 3.0f64.sqrt();
    let p0 = poly_n::<5>(&[([0, 0, 2, 0, 0], 1.0), ([2, 0, 2, 0, 0], 1.0), ([0, 0, 0, 0, 0], -1.0)]);
    let p1 = poly_n::<5>(&[([0, 0, 0, 2, 0], 1.0), ([0, 2, 0, 2, 0], 1.0), ([0, 0, 0, 0, 0], -1.0)]);
    let p2 = poly_n::<5>(&[([1, 0, 0, 0, 1], 1.0), ([0, 1, 0, 0, 1], -1.0), ([0, 0, 0, 0, 0], -1.0)]);
    let p3 = poly_n::<5>(&[
        ([1, 0, 3, 0, 0], 6.0),
        ([1, 0, 0, 0, 0], -a6),
        ([1, 0, 0, 3, 0], -m8),
        ([0, 1, 0, 3, 0], m8),
        ([0, 0, 0, 0, 2], m8),
    ]);
    let p4 = poly_n::<5>(&[
        ([0, 1, 0, 3, 0], 6.0),
        ([0, 1, 0, 0, 0], -a6),
        ([1, 0, 3, 0, 0], m7),
        ([0, 1, 3, 0, 0], -m7),
        ([0, 0, 0, 0, 2], -m7),
    ]);
    let sys = System::new(vec![p0, p1, p2, p3, p4]);
    let mut opts = Options::default();
    opts.retries = 4;
    opts.restarts = 2;
    let t0 = Instant::now();
    let out = pandsysroots::solve(&sys, &opts);
    let dt = t0.elapsed().as_secs_f64();
    let cert = out.balls.iter().filter(|b| b.certified).count();

    let equal_poles = (m7 - m8).abs() < 1e-12;
    let mut labeled: Vec<(f64, f64)> = Vec::new();
    let mut shapes: Vec<(f64, f64)> = Vec::new();
    let mut max_err = 0.0f64;
    for b in &out.balls {
        if !b.certified { continue; }
        if !b.center.iter().all(|c| c.im.abs() < b.radius.max(1e-7)) { continue; }
        let (u, v, s, t, w) = (b.center[0].re, b.center[1].re, b.center[2].re, b.center[3].re, b.center[4].re);
        if s <= 1e-4 || t <= 1e-4 || w <= 1e-4 || u - v <= 1e-4 { continue; }
        let mut q = [[0.0; 3]; 8];
        for k in 0..6 {
            let th = (k as f64) * PI / 3.0;
            q[k] = [th.cos(), th.sin(), 0.0];
        }
        q[6] = [0.0, 0.0, u];
        q[7] = [0.0, 0.0, v];
        let masses = [1.0, 1.0, 1.0, 1.0, 1.0, 1.0, m7, m8];
        let (err, _) = check_24eq(&q, &masses);
        if err > 1e-6 { continue; }
        max_err = max_err.max(err);
        if !labeled.iter().any(|&(uu, vv)| (uu - u).abs() + (vv - v).abs() < 1e-4) {
            labeled.push((u, v));
        }
        let (cu, cv) = if equal_poles {
            if u + v >= -1e-6 { (u, v) } else { (-v, -u) }
        } else {
            (u, v)
        };
        if !shapes.iter().any(|&(uu, vv)| (uu - cu).abs() + (vv - cv).abs() < 1e-4) {
            shapes.push((cu, cv));
        }
    }
    assert_eq!(labeled.len(), expected_labeled, "C6v {} labeled: expected {}, got {}", label, expected_labeled, labeled.len());
    assert_eq!(shapes.len(), expected_shapes, "C6v {} shapes: expected {}, got {}", label, expected_shapes, shapes.len());
    println!(
        "[C6v Hex+2p]    m=({:.2},{:.2}) {:10} | cert={:3}/{:3} | real={} ({} shapes) | max24err={:.2e} | {:.3}s",
        m7, m8, label, cert, out.bound, labeled.len(), shapes.len(), max_err, dt
    );
}

fn main() {
    println!("==============================================================================================");
    println!("HOMOTOPY-FREE POLYNOMIAL CERTIFICATION (pandsysroots v0.34.0): SPATIAL 8-BODY SUBSYSTEMS");
    println!("==============================================================================================");
    solve_square_prism();
    solve_square_antiprism();
    solve_nested_tetrahedra(1.0, true, 1, "Regular Cube");
    solve_nested_tetrahedra(0.2, true, 1, "Asym dual Td");
    solve_nested_tetrahedra(5.0, true, 1, "Heavy dual Td");
    solve_nested_tetrahedra(1.0, false, 1, "Nested Tet P53");
    solve_nested_tetrahedra(0.2, false, 1, "Light nested");
    solve_nested_tetrahedra(5.0, false, 1, "Heavy nested");
    solve_c6v(1.20, 1.20, 1, 1, "above cliff");
    solve_c6v(1.14, 1.14, 5, 3, "below cliff");
    solve_c6v(1.00, 1.00, 5, 3, "P07/P31/P32");
    solve_c6v(0.80, 0.30, 5, 5, "asym poles");
    println!("ALL 12 HOMOTOPY-FREE 8-BODY BENCHMARKS PASSED AND VERIFIED ON ALL 24 CARTESIAN EQUATIONS!");
}

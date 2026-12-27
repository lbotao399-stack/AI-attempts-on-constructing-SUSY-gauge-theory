// Finite exact checks of gap_dyadic_moment_dec27.md, Issue 305.
// Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026.
// Run with Node.js. Uses BigInt and no approximate comparisons.
// This code checks algebra on finite inputs only.
function dyadicChecks() {
  "use strict"
  const counts = {}
  function test(label, value) {
    if (!value) throw new Error("failed " + label)
    counts[label] = (counts[label] || 0) + 1
  }
  const sq = x => x*x
  const two = i => 2n**BigInt(i)
  const total = x => x.reduce((a,b) => a+b, 0n)

  // Normalize the mass scale s to 1. M=m/16, 1/2<M<=1.
  // Rational rapidity parameter u/v gives E/M=(u/v+v/u)/2.
  // The common denominator of E, |p|, M below is 32*u*v.
  for (let v=1n; v<=5n; v++) for (let u=v; u<=180n; u++) {
    for (let m=9n; m<=16n; m++) {
      const d = 32n*u*v, e = m*(sq(u)+sq(v)), p = m*(sq(u)-sq(v))
      const mass = m*2n*u*v
      test("timelike column", sq(e)-sq(p)===sq(mass) && 2n*mass>d && mass<=d)
      // Choose the smallest n in 1,2,4,... with E<=n.
      let n=1n
      while (e>n*d) n*=2n
      if (n===1n) {
        test("identity band", e<=d && 2n*e>d)
        continue
      }
      test("radial shell", 2n*e>n*d && e<=n*d)
      test("mass part", n*(e-p)<=2n*d)
      // Evaluate the entire range of cap errors at rational samples,
      // including the worst admissible chord and exact axis.
      for (const z of [0n,1n,3n,7n,8n]) {
        // cos(theta)=a/b, 0<=2*(1-cos)<=n^-2
        const b=16n*sq(n), a=b-z
        const x=p*a, y=e*b, denom=d*b
        test("cap part", 2n*n*(p*b-x)<=denom)
        const e2=sq(n)*(y-x)+y+x
        const x2=sq(n)*(x-y)+x+y
        const denom2=2n*n*denom
        test("boost target", e2>0n && 4n*e2<=9n*denom2)
        const perp2=sq(p)*(sq(b)-sq(a))
        test("unchanged invariant band",
          sq(e2)-sq(x2)-4n*sq(n)*perp2===sq(2n*n*mass*b))
      }
    }
  }

  // Two caps occupy 1-c of the sphere where c is the absolute
  // direction cosine at the boundary. Their transverse fraction
  // squared is 1-c^2. Also check the derivative inverse on A(s).
  for (let b=1n; b<=100n; b++) for (let a=0n; a<=b; a++) {
    test("two caps", b*(b-a)<=sq(b)-sq(a))
    const m2=sq(b)-sq(a)
    // E=b/32, |p|=a/32 on the s=1 timelike test window.
    if (b<=96n && 4n*m2>sq(32n) && m2<=sq(32n))
      test("original null derivative", 24n*(b-a)>32n)
  }

  // Normalized radial cost of an invariant mass band k steps
  // below the energy scale, before and after (3). Test both
  // exponents directly, then the triangular sum (4).
  for (const [p,q] of [[9,3],[10,6]]) {
    const r=q+2, loss=p-r
    for (let k=0; k<=128; k++) {
      const capCount = 1n+16n*total(Array.from({length:k},(_,i)=>two(r*(i+1))))
      test("radial geometric cost", capCount*(two(r)-1n)<=16n*two(r*(k+1)))
    }
    for (let alpha=0; alpha<loss; alpha++) {
      const f=two(loss-alpha)
      for (const length of [1,2,3,8,31,64]) {
        // Test all individual basis masses and a nontrivial mixture.
        for (let t=0;t<=length;t++) {
          const u=Array.from({length}, (_,i)=>
            t===length ? BigInt((i*i+3*i+5)%19) : BigInt(i===t))
          const m=length-1
          let weighted=0n, boundary=0n, endpoint=0n
          for (let j=0;j<length;j++) {
            boundary+=u[j]*f**BigInt(m-j)
            for (let k=0;j+k<length;k++) {
              // common denominator f^m
              weighted+=u[j+k]*f**BigInt(m-k)
              endpoint+=u[j+k]
            }
          }
          test("triangular finite remainder",
            (f-1n)*weighted+boundary===total(u)*f**BigInt(length))
          test("summable kernel", (f-1n)*weighted<=total(u)*f**BigInt(length))
          // At alpha=p-q-2 the normalized kernel is identically one.
          test("endpoint multiplicity", endpoint===total(u.map((v,i)=>v*BigInt(i+1))))
        }
      }
    }
  }

  // Exponents are doubled to include half-integers. Keep
  // conjugation order explicit: U^-1 F U has weight +h,
  // so U F U^-1 has factor exp(-h*eta) = t^h.
  for (let h2=0; h2<=40; h2++) {
    for (let j=1; j<=24; j++) {
      // Algebraic test on sequences at log-spaced points.
      // n=4^j. The shift U fixes the constant "vacuum".
      const U=f=>k=>f(k-j)
      const inverse=f=>k=>f(k+j)
      const F=f=>k=>two(k*h2)*f(k)
      const omega=()=>1n, k=2*j+1
      const weight=two(j*h2)
      test("boost conjugation", inverse(F(U(omega)))(k)===weight*F(omega)(k)
        && U(F(inverse(omega)))(k)*weight===F(omega)(k))
      // Cost at t=4^(-j). Compare denominators after the
      // inner odd bound, outer charge and null inverse.
      const inner=two(j*(h2+3)), outer=two(j), derivative=two(2*j)
      test("inner outer derivative", inner*outer===derivative*two(j*(h2+2)))
    }
  }
  for (let j=0; j<=96; j++) for (let l=0; l<=j; l++) {
    // b_j=1/(3*2^j), r=2^l. Compare the squared coefficients
    // of the original M_r column in (10), clearing denominators.
    const den=3n*two(j), r=two(l)
    const tDen=den/r
    test("scaled integral weight", den**6n*r**2n===tDen**6n*r**8n)
    test("two scale cutoffs", tDen>=3n && r<=den/3n && den===r*tDen)
  }

  // Integrating over a fixed scalar atom E=e/2^d with K=1,...,9
  // gives a nested sum of b_j^-9 for all b_j=2^-j >= E/K.
  for (let K=1n; K<=9n; K++) for (let e=1n; e<=41n; e++) {
    for (let d=0; d<=20; d++) {
      let j0=0
      while (two(j0)<K) j0++
      let cost=0n
      for (let j=j0; e*two(j)<=K*two(d); j++) cost+=two(9*j)
      test("nested intervals", cost*e**9n*(two(9)-1n)<=two(9)*(K*two(d))**9n)
    }
  }

  // Rational tolerance eta=u/v, total budget B. Exact floor
  // and block size, including equality at integral ratios.
  for (let u=1n; u<=16n; u++) for (let v=1n; v<=16n; v++) {
    for (let B=0n; B<=100n; B++) {
      const N=B*sq(v)/sq(u)
      test("finite starting interval",
        N*sq(u)<=B*sq(v) && (N+1n)*sq(u)>B*sq(v))
    }
  }
  return {groups:Object.keys(counts).length,
    total:Object.values(counts).reduce((x,y)=>x+y,0), counts}
}

console.log(JSON.stringify(dyadicChecks()))

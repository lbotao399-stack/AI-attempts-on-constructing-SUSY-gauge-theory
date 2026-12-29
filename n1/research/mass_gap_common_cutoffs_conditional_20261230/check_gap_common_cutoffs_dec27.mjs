// Exact finite controls for gap_common_cutoffs_dec27.md, Issue 305.
// Li Botao, operator. OpenAI Codex GPT-6 /root. No dependencies.
// Use a modern ECMAScript runtime with BigInt. No floating point tolerances.
// These are checks of formulas and order of quantifiers, not analytic proofs.
function commonCutoffChecks() {
  "use strict"
  const counts = {}
  function check(group, result, detail = "") {
    if (!result) throw new Error(group + " failed " + detail)
    counts[group] = (counts[group] || 0) + 1
  }
  const sq = x => x * x
  const absolute = x => x < 0n ? -x : x
  const dot = (x, y) => x.reduce((a, z, k) => a + z * y[k], 0n)
  const plus = (x, y) => x.map((a, k) => a + y[k])
  const scale = (x, s) => x.map(a => a * s)
  const directions = []
  // Stereographic coordinates on the rational sphere plus the missed pole.
  for (let q = 1n; q <= 6n; q++) {
    for (let a = -8n; a <= 8n; a++) {
      for (let b = -8n; b <= 8n; b++) {
        const t = sq(q) + sq(a) + sq(b)
        const x = [2n*q*a, 2n*q*b, sq(q)-sq(a)-sq(b)]
        check("null directions", dot(x, x) === sq(t))
        directions.push([t, x])
      }
    }
  }
  directions.push([1n, [0n, 0n, -1n]])
  const sizes = [1n, 2n, 3n, 4n, 5n, 8n, 13n, 16n, 31n]
  for (const n of sizes) {
    const cells = new Map()
    for (const [t, x] of directions) {
      const code = x.map(c => ((t+c)*n)/t)
      check("inclusive grid", code.every(c => c >= 0n && c <= 2n*n))
      const key = code.join(",")
      if (!cells.has(key)) cells.set(key, [t, x])
      const [v, u] = cells.get(key)
      const diff = plus(scale(x, v), scale(u, -t))
      check("squared diameter", sq(n)*dot(diff,diff) <= 3n*sq(t*v))
      // The numerator of the downward null energy over 2*n*v.
      const a = dot(x, u)
      const num = sq(n)*(t*v-a) + t*v+a
      check("null boost", num >= 0n && num <= 4n*t*v)
      // Enlarge to the entire strip t0-t <= b/n^2 with t=|x|.
      // For n>1 test the join t=b*(1-1/n^2) of the two bounding
      // lines. For n=1 take the interior sample t=b/2.
      const r = n === 1n ? 1n : sq(n)-1n
      // Use b=t*(r+1)/r and t0=b. Add t/r to the old time.
      check("outer strip", num*r+(sq(n)+1n)*t*v <= 6n*t*v*(r+1n))
      check("axial spin entries", [1n,-1n].every(s =>
        sq((n+1n)*v + s*(n-1n)*u[2]) <= 4n*sq(n*v)))
      check("transverse spin entries",
        sq(n-1n)*(sq(u[0])+sq(u[1])) <= 4n*sq(n*v))
      // Multiply each vector-matrix entry by 2*n*v^2.
      const den = 2n*n*sq(v)
      for (const sign of [-1n, 1n]) {
        const row = [0n, 0n, 0n, 0n]
        row[0] = (sq(n)+1n)*sq(v)
        for (let i=1; i<=3; i++) row[i] = sign*(sq(n)-1n)*u[i-1]*v
        const matrix = [row]
        for (let i=0; i<3; i++) {
          matrix.push([row[i+1], ...u.map((z,j) =>
            (i===j ? den : 0n) + sq(n-1n)*u[i]*z)])
        }
        check("vector boost", matrix.flat().every(z => absolute(z) <= n*den))
        // Check the Minkowski pairing for all pairs of rows.
        for (let i=0; i<4; i++) {
          for (let j=i; j<4; j++) {
            const a = matrix[i], b = matrix[j]
            const product = 2n*a[0]*b[0]-dot(a,b)
            check("Lorentz pairing",
              product === (i!==j ? 0n : i===0 ? sq(den) : -sq(den)))
          }
        }
      }
    }
    check("cover size", BigInt(cells.size) <= (2n*n+1n)**3n &&
      (2n*n+1n)**3n <= 27n*n**3n)
    // At zero spatial momentum use t0 = k/(8*n^2) and b = 1.
    for (let k=0n; k<=8n; k++) {
      const numerator=(sq(n)+1n)*k
      check("rest ray and vertex", k===0n ? numerator===0n : numerator<=16n*sq(n))
    }
    for (const [p,q,d] of [[9n,3n,3n], [10n,6n,1n]]) {
      check("power balance", (2n*n+1n)**3n * n**q * n**d <= 27n*n**p)
    }
  }

  // Integer denominators of the trial energies, through index 1025.
  const den = [1n]
  for (let j=1; j<=1025; j++) den.push(den.at(-1)*BigInt(j+1))
  for (const n of sizes) {
    for (let j=Number(sq(n)); j<den.length-1; j++) {
      check("disjoint mass windows", den[j+1] > den[j]*sq(n))
    }
  }
  // A moving point mass shows why a uniform single-level estimate
  // does not follow by interchanging block averaging and supremum.
  for (let n=1; n<=128; n++) {
    let largest = 0
    const maxima = Array(n+1).fill(0)
    for (let l=n; l<=2*n; l++) {
      let a=0
      for (let j=n; j<=2*n; j++) {
        const entry = (l===j ? 1 : 0)
        a += entry
        maxima[j-n] = Math.max(maxima[j-n],entry)
      }
      largest = Math.max(largest,a)
    }
    const sumOfMax = maxima.reduce((x,y)=>x+y,0)
    check("quantifier order", largest===1 && sumOfMax===n+1 && largest<sumOfMax)
  }

  // The noncommuting letters represent an odd real charge q and
  // two even contractions a,b. No commutations are assumed.
  const letter = a => [[a,1n]]
  const neg = x => x.map(([w,n]) => [w,-n])
  const prod = (x,y) => x.flatMap(([u,m])=>y.map(([v,n])=>[u+v,m*n]))
  const comm = (x,y) => prod(x,y).concat(neg(prod(y,x)))
  const anti = (x,y) => prod(x,y).concat(prod(y,x))
  function equal(x,y) {
    const coeff = new Map()
    for (const [w,m] of x.concat(neg(y))) coeff.set(w,(coeff.get(w)||0n)+m)
    return [...coeff.values()].every(z=>z===0n)
  }
  const q=letter("q"), a=letter("a"), b=letter("b"), y=letter("y")
  check("odd square identity",equal(anti(q,comm(q,a)),comm(prod(q,q),a)))
  const even = comm(comm(prod(q,q),a),b)
  const odd = anti(q,comm(comm(q,a),b))
  const lhs = anti(comm(q,a),comm(q,b))
  check("locality Jacobi identity", equal(lhs,even.concat(neg(odd))))
  check("reject reversed sign", !equal(lhs,even.concat(odd)))
  check("variation Jacobi identity", equal(anti(comm(q,a),y),
    anti(q,comm(a,y)).concat(neg(comm(a,anti(q,y))))))

  // The graph commutator is a sum with all time commutators
  // to the left. Test both positive and negative transfers.
  for (let m=1n; m<=20n; m++) for (let x=1n; x<=12n; x++) {
    for (let y=1n; y<=12n; y++) {
      let binom=1n, v=0n
      for (let k=1n; k<=m; k++) {
        binom = (binom*(m-k+1n))/k
        v += binom*(x-y)**k * y**(m-k)
      }
      check("graph commutator", v===x**m-y**m)
    }
  }
  // Compare exponents after raising the two ratios to the fifth power.
  for (let l=2; l<=60; l++) for (let n=0; n<=128; n++) {
    const current = -12*l-24*n
    const next = current-24
    check("first induction ratio",12*l+24*n+6*current-5*next===120)
    check("second induction ratio",-132*l-120*n-5*next===120-72*l)
    for (const M of [56,64,128]) {
      check("high transfer", (4-M)*l+(8-M)*n<=-44*l-40*n)
    }
  }
  return {groups: Object.keys(counts).length,
    total: Object.values(counts).reduce((x,y)=>x+y,0), counts}
}

console.log(JSON.stringify(commonCutoffChecks()))

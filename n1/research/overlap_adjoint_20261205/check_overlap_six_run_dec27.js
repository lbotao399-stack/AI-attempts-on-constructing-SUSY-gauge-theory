// Finite checks of the six-run path and Ward notes. Issue 305.
// Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
// Run with Node.js. All arithmetic comparisons are exact. No estimates
// on a measure or assertion of uniformity are tested by this script.
function runSixRunChecks() {
  "use strict"
  const counts = {}
  function check(name, ok) {
    if (!ok) throw new Error("Failed " + name)
    counts[name] = (counts[name] || 0) + 1
  }
  const range = n => Array.from({length:n}, (_,i)=>i)
  const sum = a => a.reduce((x,y)=>x+y,0)
  const delta = (i,j) => Number(i===j)
  // The 24 proper signed permutations integrate first and second
  // adjoint entries exactly. This is a finite moment check only.
  const perms = [[0,1,2],[1,2,0],[2,0,1],[0,2,1],[2,1,0],[1,0,2]]
  const rotations = []
  const axes = range(3)
  for (const [i,p] of perms.entries()) for (const a of [-1,1])
    for (const b of [-1,1]) {
      const signs = [a,b,(i<3?1:-1)*a*b]
      rotations.push(axes.map(j=>axes.map(k=>delta(p[j],k)*signs[j])))
    }
  const times = (A,B)=>axes.map(i=>axes.map(j=>sum(axes.map(k=>A[i][k]*B[k][j]))))
  const tr = A=>axes.map(i=>axes.map(j=>A[j][i]))
  for (const i of axes) for (const j of axes)
    check("one adjoint",sum(rotations.map(R=>R[i][j]))===0)
  for (const [i,A] of rotations.entries()) for (const [j,B] of rotations.entries()) {
    const left = rotations.map(R=>times(A,R))
    const right = rotations.map(R=>times(B,R))
    const V = times(A,tr(B))
    for (const a of axes) for (const b of axes)
      for (const c of axes) for (const d of axes) {
        const t = sum(rotations.map((_,k)=>left[k][a][c]*right[k][b][d]))
        check("common suffix projector", t===8*V[a][b]*delta(c,d))
      }
    check("connector reversal", JSON.stringify(tr(V))===JSON.stringify(times(B,tr(A))))
  }

  // Positive runs in the cube. A bond is keyed by its axis and tail.
  function walk(o,z,P,six=true) {
    const x = z.map((t,i)=>t-o[i]), v = o.slice()
    const runs = six ? [[1,x[1]],[2,x[2]],[0,Math.max(0,x[0]-P)],
       [3,Math.max(0,x[3]-P)],[0,Math.min(x[0],P)],[3,Math.min(x[3],P)]]
       : range(4).map(i=>[i,x[i]])
    const blocks = runs.map(([axis,n])=>range(n).map(()=>{
      const bond = axis+":"+v.join(",")
      v[axis]++
      return bond
    }))
    const path = blocks.flat()
    check("runs reach prescribed site",v.every((t,i)=>t===z[i]))
    check("simple path",new Set(path).size===path.length)
    return {blocks,path,bonds:new Set(path)}
  }
  const origin = [0,0,0,0]
  for (const P of [2,3,4,5]) {
    const z = [P+9,12,12,P+9]
    const p = walk(origin,z,P)
    for (const i of range(2*P-1)) for (const j of range(2*P-1))
      for (const k of range(2*P-1)) for (const l of range(2*P-1)) {
        const target = [i,j,k,l].map((t,r)=>z[r]+t-P+1)
        const q = walk([3,3,3,3],target,P)
        const t = walk([3,3,3,3],target,P,false)
        check("six against four",p.blocks[4].every(b=>!t.bonds.has(b)))
        if (target.some((x,r)=>r<3 && x!==z[r]))
          check("different transverse coordinate",p.blocks[5].every(b=>!q.bonds.has(b)))
        else if (target[3]!==z[3])
          check("different time",p.blocks[4].every(b=>!q.bonds.has(b)))
      }
    for (const mask of range(16)) {
      const r = range(4).map(i=>mask&(1<<i)?3:0)
      const s = walk(r,z,P)
      let u=p.path.length, v=s.path.length
      while (u>0 && v>0 && p.path[u-1]===s.path[v-1]) {u--;v--}
      check("terminal cancellation",Math.min(p.path.length-u,s.path.length-v)>=2*P)
      if (!mask) check("equal corners",u===0&&v===0)
      else {
        const last = [1,2,0,3].filter(i=>r[i]!==0).pop()
        const tail = p.path.slice(u-3,u)
        check("last unequal corner",tail.length===3&&tail.every(b=>b.startsWith(last+":")))
        if (last===1) check("straight connector",v===0&&u===3&&tail[0]==="1:0,0,0,0")
        else check("moving transverse line",tail.every(b=>Number(b.split(":")[1].split(",")[1])===z[1]))
      }
    }
  }
  for (let k=2;k<=100;k++)
    check("secondary ray cycles",7*(k-1)-3*k>=1)
  for (const q of [0,1,2]) for (const h of [0,1,2]) {
    if (q+h===0) continue
    const twiceLinear = q===1 ? 1 : 2
    check("gauge tag linear growth",twiceLinear-2*h-q<=0)
  }

  // An explicit Grassmann algebra, odd symbols in increasing bit order.
  // The four curvature tags at the end are commuting square-zero.
  // Only small nonnegative bit masks occur, and coefficients use BigInt.
  const x = i=>1<<i
  const A = x(0), B=x(1), C=x(2), D=x(3)
  const eq = [[A,B],[C,D]], psi=[x(4),x(5)]
  const spectator = [x(6),x(7)]
  const lam = [[x(8),x(9)],[x(10),x(11)],[x(12),x(13)]]
  const omega = x(14)-x(8)
  const odd = x(14)-1
  const z = range(4).map(i=>x(i+14))
  const one = ()=>new Map([[0,1n]])
  function add(P,m,c) {
    if (c===0n) return
    const v=(P.get(m)||0n)+c
    if (v===0n) P.delete(m)
    else P.set(m,v)
  }
  function sign(m,n) {
    let s=1n
    for(let t=n&odd;t;t&=t-1) {
      const lower=t&-t
      for (let i=(m&odd)&~(2*lower-1);i;i&=i-1) s=-s
    }
    return s
  }
  // Multiply by one plus a specified monomial in canonical order.
  function include(P,m,c) {
    for (const [k,val] of [...P]) if ((m&k)===0)
      add(P,m|k,c*val*sign(k,m))
  }
  function accumulate(P,Q,w) {
    for(const [k,v] of Q) add(P,k,v*w)
  }
  function top(P) {
    const Q=new Map()
    for(const [m,v] of P) if ((m&omega)===omega) add(Q,m^omega,v)
    return Q
  }
  function compare(label,P,Q) {
    // Include every source sublist, also those with coefficient zero.
    for(let m=0;m<4096;m++) {
      const key=(m&255)|((m>>8)<<14)
      check(label,(P.get(key)||0n)===(Q.get(key)||0n))
    }
  }
  const h=[[1n,2n],[-2n,1n],[3n,1n],[1n,-1n]]
  const d=[2n,3n], spin=[-1n,2n]
  const quadrature=[[-3n,1n],[0n,4n],[3n,1n]]
  // The variance is 3. The three-node quadrature has exact Gaussian
  // moments through degree five, enough for four Y and one hit per site.
  for (const [k,m] of [1n,0n,3n,0n,27n,0n].entries())
    check("site moments",quadrature.reduce((s,[t,w])=>s+w*t**BigInt(k),0n)===6n*m)
  function purePairs(P) {
    for (const i of range(4)) for (const j of range(i))
      include(P,z[i]|z[j],3n*(h[i][0]*h[j][0]+h[i][1]*h[j][1]))
  }
  function mixedTriples(P,s) {
    for (const i of range(4)) for (const k of range(2))
      include(P,z[i]|eq[k][0]|psi[k],-3n*h[i][k]*spin[k]*s)
  }
  for (const mass of [0n,5n]) {
    const direct=new Map()
    for (const [f,w] of quadrature) for(const [g,v] of quadrature) {
      const P=one(), sites=[f,g]
      for (const k of range(2)) {
        // C = [[0,1],[-1,0]]. Bare occupation is exp(+d lambda0 lambda1).
        include(P,lam[k][0]|lam[k][1],d[k])
        for (const b of range(2)) include(P,eq[k][b]|lam[k][b],d[k])
        include(P,psi[k]|lam[k][1],spin[k]*sites[k])
        // exp(-xi^T D C^{-1} xi/2)
        include(P,eq[k][0]|eq[k][1],d[k])
      }
      include(P,lam[2][0]|lam[2][1],mass)
      for (const t of range(2)) include(P,spectator[t]|lam[2][t],1n)
      for (const i of range(4)) include(P,z[i],h[i][0]*f+h[i][1]*g)
      accumulate(direct,top(P),w*v)
    }
    // Every coefficient contains the common denominator 6*6 from
    // quadrature. Do not divide by the vacuum, including at mass=0.
    const norm=36n*d[0]*d[1]
    const marked=spectator[0]|spectator[1]
    const reference=new Map()
    add(reference,0,norm*mass)
    add(reference,marked,-norm)
    check("vacuum coefficient",(direct.get(0)||0n)===norm*mass)
    check("saturated coefficient",direct.get(marked)===-norm)
    purePairs(reference)
    const raw=new Map(reference)
    mixedTriples(raw,1n)
    compare("direct Berezin versus signed partition",direct,raw)
    const corrected=new Map(direct)
    mixedTriples(corrected,-1n)
    compare("all restrictions of corrected polynomial",corrected,reference)
    const wrong=new Map(direct)
    mixedTriples(wrong,1n)
    const key=z[0]|eq[0][0]|psi[0]|marked
    check("wrong sign detected",wrong.get(key)===2n*direct.get(key)&&direct.get(key)!==0n)
    mixedTriples(corrected,1n)
    compare("inverse restores direct polynomial",corrected,direct)
  }
  return {checks:sum(Object.values(counts)),groups:Object.keys(counts).length,counts}
}
console.log(JSON.stringify(runSixRunChecks()))

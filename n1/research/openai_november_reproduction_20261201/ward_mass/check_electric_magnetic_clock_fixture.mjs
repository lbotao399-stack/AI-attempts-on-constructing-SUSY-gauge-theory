// Exact finite coherent-spin fixture on the two AP arcs. All integers are BigInt.
function assert(x) { if (!x) throw new Error("clock contrast mismatch"); }
let nchecks = 0;
const norm = ([x,y]) => x*x+y*y;
const add = ([x,y],[u,v]) => [x+u,y+v];
const sub = ([x,y],[u,v]) => [x-u,y-v];
const dot = ([x,y],[u,v]) => x*u+y*v;
for (const r of [2n,3n,4n,5n]) for (const s of [-1n,1n]) {
  // Multiply both weights at the original clock by r^N, keeping the original ratio.
  const N=36n,t=12n, w=r**(N-t), v=r**t;
  // 2*r times the centered derivative multiplier, for λ_high=1, λ_low=1/r.
  const ell = 1n-r*r;
  for(let x=-4n;x<=4n;x++) for(let y=-4n;y<=4n;y++)
  for(let u=-4n;u<=4n;u++) for(let z=-4n;z<=4n;z++){
    const E=[x,y], B=[u,z], G=3n, A=4n*x;
    const D=add(E,B).map(q=>2n*ell*q); // derivative in units 1/(4*r)
    const X=sub(E,B).map(q=>3n*r*s*q); // 3/4*gamma_0*(E-B) in the same units
    const C=(G+s*A)*w+(G-s*A)*v;
    const full=C*(-norm(D)+dot(D,add(D,X)));
    const diagonal=C*6n*r*s*ell*(norm(E)-norm(B));
    // r times the raw difference between neighbor weights is ±ell times original weight.
    const diff1=s*ell*(w+v)*(norm(E)-norm(B));
    const diff2=ell*(w-v)*(norm(E)-norm(B));
    const clocks=6n*r*(G*diff1+A*diff2);
    assert(full===diagonal&&clocks===diagonal); nchecks++;
  }
}
console.log(nchecks+" exact coherent two-arc cases passed");

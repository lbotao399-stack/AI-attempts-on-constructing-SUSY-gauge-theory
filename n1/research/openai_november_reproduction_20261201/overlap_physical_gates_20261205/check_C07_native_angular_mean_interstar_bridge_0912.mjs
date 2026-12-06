// Exact arithmetic for color parity, order of the genuine bridge, and spin grade.
let ctr=0;const ok=x=>{if(!x)throw Error("bridge check");ctr++};
const e=[[1,0,0],[0,1,0],[0,0,1]];
const flip=(a,k)=>a.map(x=>k*x);
const dp=(a,b)=>a.reduce((s,x,j)=>s+x*b[j],0);
const cp=(a,b)=>[a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]];
const R=(a,x)=>x.map((b,j)=>2*dp(a,x)*a[j]-b);
const eq=(a,b)=>a.every((x,j)=>x===b[j]);
for(let i=0;i<3;i++)for(let j=0;j<3;j++)if(i!==j)
for(const sa of [1,-1])for(const sb of [1,-1]){
 const a=flip(e[i],sa),b=flip(e[j],sb),c=cp(a,b);
 ok(dp(a,cp(a,cp(b,b)))===0);
 ok(dp(a,cp(b,cp(a,b)))===1);
 ok(eq(R(a,a),a)&&eq(R(a,b),flip(b,-1))&&eq(R(a,c),flip(c,-1)));
 ok(eq(R(b,b),b)&&eq(R(b,a),flip(a,-1))&&eq(R(b,c),flip(c,-1)));
 for(let x=-3;x<=3;x++)for(let y=-3;y<=3;y++)for(let z=-3;z<=3;z++){
  const q=[x,y,z];
  ok(eq(R(a,cp(q,b)),cp(R(a,q),R(a,b))));
  ok(eq(R(b,cp(q,a)),cp(R(b,q),R(b,a))));
 }
}
const cl=(xs)=>{let m=0,s=1;for(const y of xs){for(let j=y+1;j<4;j++)if(m>>j&1)s=-s;m^=1<<y;}return [m,s];};
ok(eq(cl([1,3,0,2,1,0]),[12,-1]));
ok(eq(cl([2,3,2,3]),[0,-1]));
ok(eq(cl([1,1,1,0]),[3,-1]));
// The exact angular mean kills all Taylor monomials except t-odd/s-odd/r-even under the three involutions.
for(let t=0;t<=21;t++)for(let s=0;s<=21;s++)for(let r=0;r<=21;r++){
 const coefficient=(1-(-1)**t)*(1-(-1)**s)*(1+(-1)**r);
 ok(coefficient===(t%2&&s%2&&!(r%2)?8:0));
 if(coefficient&&t+s+r>2)ok(t+s+r>=4);
}
console.log(ctr+" exact ordered bridge, color reflection and Taylor parity identities passed.");

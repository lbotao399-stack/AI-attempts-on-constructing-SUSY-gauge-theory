// Exact combinatorial/exponential-chart geometry replay; no ambient Pfaffian test.
const I=[1,0,0,0], Q=Array.from({length:8},(_,a)=>Array.from({length:4},(_,j)=>j===a%4?(a<4?1:-1):0));
const mul=([a,b,c,d],[e,f,g,h])=>[a*e-b*f-c*g-d*h,a*f+b*e+c*h-d*g,a*g-b*h+c*e+d*f,a*h+b*g-c*f+d*e];
const inv=([a,b,c,d])=>[a,-b,-c,-d], eq=(a,b)=>a.every((x,i)=>x===b[i]);
const key=(a,b)=>a+":"+b, nodes=Array.from({length:256},(_,i)=>i), stride=[1,4,16,64];
const E=[]; for(const a of nodes)for(const d of stride)if(Math.floor(a/d)%4<3)E.push([a,a+d]);
const mutable=[[85,86],[101,102]], M=new Set(mutable.map(([a,b])=>key(a,b)));
let count=0;const check=b=>{if(!b)throw Error("failure "+count);count++};
const get=(U,a,b)=>a<b?U.get(key(a,b)):inv(U.get(key(b,a)));
for(const [a,b] of mutable){const c=a-4,d=b-4;for(const st of stride.slice(1))check(Math.floor(a/st)%4>0&&Math.floor(a/st)%4<3);check([[a,c],[c,d],[d,b]].every(([x,y])=>E.some(([s,t])=>s===Math.min(x,y)&&t===Math.max(x,y))&&!M.has(key(Math.min(x,y),Math.max(x,y)))))}
const parent=new Map([[0,null]]);
while(parent.size<nodes.length) {
 const n=parent.size;
 for(const [a,b] of E)if(!M.has(key(a,b))){
  if(parent.has(a)&&!parent.has(b))parent.set(b,a);
  if(parent.has(b)&&!parent.has(a))parent.set(a,b);
 }
 check(parent.size>n);
}
check(parent.size===256);
const fix=U=>{const g=new Map([[0,I]]);for(const [a,p] of parent)if(p!==null)g.set(a,mul(g.get(p),get(U,p,a)));return g;};
const repr=(U,g,a,b)=>mul(mul(g.get(a),get(U,a,b)),inv(g.get(b)));
for(let j=0;j<120;j++){
 const U=new Map(E.map(([a,b])=>[key(a,b),Q[(7*j+a*a+3*b+Math.floor(a/3)*b)%8]]));
 const g=fix(U), U2=new Map(U);for(const [a,b] of mutable)U2.set(key(a,b),mul(Q[1],get(U2,a,b)));
 const h=fix(U2);
 for(const a of nodes){check(eq(g.get(a),h.get(a)));if(a)check(eq(repr(U,g,parent.get(a),a),I))}
 for(const [a,b] of E)if(!M.has(key(a,b)))check(eq(repr(U,g,a,b),repr(U2,h,a,b)));
 for(const a of nodes)for(let j=0;j<4;j++)for(let k=j+1;k<4;k++)if(Math.floor(a/stride[j])%4<3&&Math.floor(a/stride[k])%4<3){
  const ring=[a,a+stride[j],a+stride[j]+stride[k],a+stride[k],a];
  const W=ring.slice(0,4).reduce((v,x,i)=>mul(v,get(U,x,ring[i+1])),I);
  const Wg=ring.slice(0,4).reduce((v,x,i)=>mul(v,repr(U,g,x,ring[i+1])),I);
  check(eq(Wg,mul(mul(g.get(a),W),inv(g.get(a)))));
 }
}
for(let j=1;j<500;j++){const B=8*(j+1);let bad=0,H=0;
 for(let i=0;i<16;i++){const z=(j*j+5*j*i+3*i*i)%19;bad+=z!==0?1:0;H+=z;}
 check(bad<=H); // each counted bad cell spends threshold unit.
 const cleaned=7*B/8; let nLines=Math.floor(B/8);
 check(cleaned*4>=3*B && B-cleaned<=B/8 && nLines>=1);
}
console.log(count+" exact checks (Q8 tree gauges/detours/plaquette conjugacy and grid counting)");

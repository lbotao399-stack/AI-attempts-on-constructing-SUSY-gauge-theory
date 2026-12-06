// Exact replay: modular quaternion calculus and periodic flux exponents.
// Run with Node. No floating point data enter any equality check.
const P=1009n, mod=x=>((x%P)+P)%P;
const inv=x=>{if(!mod(x))throw Error("zero");let a=mod(x),r=1n;for(let k=P-2n;k;k>>=1n,a=mod(a*a))if(k&1n)r=mod(r*a);return r;};
const I=[1n,0n,0n,0n], z=()=>[0n,0n,0n,0n];
const scale=(s,a)=>a.map(x=>mod(s*x)), add=(a,b)=>a.map((x,j)=>mod(x+b[j]));
const bar=a=>[a[0],...a.slice(1).map(x=>mod(-x))];
const mul=(a,b)=>[
 a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],
 a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
 a[0]*b[2]+a[2]*b[0]+a[3]*b[1]-a[1]*b[3],
 a[0]*b[3]+a[3]*b[0]+a[1]*b[2]-a[2]*b[1]].map(mod);
const eq=(a,b)=>a.every((v,i)=>v===b[i]), adj=(u,v)=>mul(mul(u,v),bar(u));
const dot=(a,b)=>mod(a.slice(1).reduce((s,v,i)=>s+v*b[i+1],0n));
const tangent=(a,b,c)=>[0n,...[a,b,c].map(mod)];
const basis=[tangent(1n,0n,0n),tangent(0n,1n,0n),tangent(0n,0n,1n)];
let n=0;const ok=x=>{if(!x)throw Error("failure "+n);n++};
for(let raw=1;raw<=96;raw++) {
 const seed=BigInt(raw), v=(i)=>tangent(5n*i*i+seed,3n*i+seed*seed,2n*i*i+7n*seed*i);
 const u=(i)=>{let t=v(i),r=dot(t,t);while(!mod(1n+r)){t=add(t,basis[0]);r=dot(t,t)}return scale(inv(1n+r),add(scale(1n-r,I),scale(2n,t)));};
 const U=Array.from({length:4},(_,i)=>u(BigInt(i+1))), V=Array.from({length:4},(_,i)=>v(BigInt(i+17)));
 for(const q of U)ok(eq(mul(q,bar(q)),I));
 for(let mask=0;mask<16;mask++){
  let pre=I,direct=z(),inc=z();
  const parts=U.map((u,i)=>mask>>i&1?bar(u):u);
  for(let i=0;i<4;i++){
   const neg=!!(mask>>i&1),x=parts[i];
   const elementary=neg?scale(-1n,mul(x,V[i])):mul(V[i],x);
   direct=add(mul(direct,x),mul(pre,elementary));
   inc=add(inc,scale(neg?-1n:1n,adj(neg?mul(pre,x):pre,V[i])));
   pre=mul(pre,x);
  }
  ok(eq(direct,mul(inc,pre)));ok(mod(-direct[0])===dot(inc,pre));
  const q=[0n,...pre.slice(1)];
  for(const e of basis){
   const cross=scale(inv(2n),add(mul(q,e),scale(-1n,mul(e,q))));
   const linear=scale(2n*pre[0],cross), even=scale(2n,add(scale(dot(q,e),q),scale(-dot(q,q),e)));
   ok(eq(add(adj(pre,e),scale(-1n,e)),add(linear,even)));
  }
 }
}
for(const N of [36,39,48]) {
 const M=N*N, flux=x=>((x%M)+M)%M;
 const u=(dir,x,y)=>dir===1?-y:dir===2&&y===N-1?N*x:0;
 const force=Array.from({length:2},()=>new Int32Array(M));
 const idx=(x,y)=>x+N*y;
 for(let x=0;x<N;x++)for(let y=0;y<N;y++){
  const X=(x+1)%N,Y=(y+1)%N;
  ok(flux(u(1,x,y)+u(2,X,y)-u(1,x,Y)-u(2,x,y))===1);
  force[0][idx(x,y)]++;force[1][idx(X,y)]++;
  force[0][idx(x,Y)]--;force[1][idx(x,y)]--;
 }
 for(const f of force)for(const x of f)ok(x===0);
}
console.log(n+" exact quaternion, Wilson incidence and cyclic flux checks");

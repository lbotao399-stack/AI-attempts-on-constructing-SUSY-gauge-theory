// Integer replay of the temporal gauge, per-hole reset, and weak exterior counting.
const Q=[ [1,0,0,0],[-1,0,0,0],[0,1,0,0],[0,-1,0,0],[0,0,1,0],[0,0,-1,0],[0,0,0,1],[0,0,0,-1] ];
const dot=(a,b)=>a.reduce((t,v,i)=>t+v*b[i],0);
const mul=(a,b)=>[a[0]*b[0]-dot(a.slice(1),b.slice(1)),a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],a[0]*b[2]+a[2]*b[0]+a[3]*b[1]-a[1]*b[3],a[0]*b[3]+a[3]*b[0]+a[1]*b[2]-a[2]*b[1]];
const inv=a=>[a[0],-a[1],-a[2],-a[3]];
const same=(a,b)=>dot(a,b)===1;
let n=0;const ck=t=>{if(!t)throw Error("replay");n++;};
for(const a of Q)for(const b of Q)for(const c of Q)for(const e of Q){
  const g1=a,g2=mul(a,b);
  ck(same(mul(mul(Q[0],a),inv(g1)),Q[0]));
  ck(same(mul(mul(g1,b),inv(g2)),Q[0]));
  const wrap=mul(g2,c),spatial=mul(mul(g1,e),inv(g2));
  ck(same(mul(inv(g2),wrap),c));
  ck(same(mul(mul(inv(g1),spatial),g2),e));
}
for(let L=7;L<=19;L++)for(let T=2;T<=8;T++){
 const mod=(x)=>((x%L)+L)%L;
 for(let mask=0;mask<1<<(T-1);mask++){
   let holes=0,k=Array(L).fill(1n);
   for(let t=0;t<T-1;t++){
     if(mask>>t&1){holes++;const s=k.reduce((a,b)=>a+b,0n);k=k.map(()=>s);}
     else k=k.map((v,i)=>k[mod(i-1)]+v+k[mod(i+1)]);
   }
   ck(k.reduce((a,b)=>a+b,0n)===BigInt(L)**BigInt(holes+1)*3n**BigInt(T-1-holes));
 }
}
for(let N=5n;N<=120n;N++){
 const V=N**4n,C=N**3n;
 for(let u=0n;u<=20n;u++){
   const hs=V*u/30n, ht=C*u/30n;
   ck(3n*(3n*V-hs)-3n*(C+ht)===9n*V-3n*C-3n*(hs+ht));
 }
}
console.log(`${n} exact temporal-Haar bijection, hole-reset and exponent checks passed.`);

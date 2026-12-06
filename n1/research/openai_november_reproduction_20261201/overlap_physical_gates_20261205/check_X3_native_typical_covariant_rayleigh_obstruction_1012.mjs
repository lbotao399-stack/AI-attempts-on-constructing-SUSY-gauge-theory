// Exact arithmetic fixtures for the rotor identity, two-column formula and path incidence.
let n=0; const chk=x=>{if(!x)throw Error("fixture "+n);n++};
const dot=(u,v)=>u.reduce((s,w,i)=>s+w*v[i],0n);
const cross=([x,y,z],[a,b,c])=>[y*c-z*b,z*a-x*c,x*b-y*a];
const add=(u,v)=>u.map((x,i)=>x+v[i]);
const sc=(c,u)=>u.map(x=>c*x);
const mul=([a,...u],[b,...v])=>[a*b-dot(u,v),...add(add(sc(a,v),sc(b,u)),cross(u,v))];
const star=([a,...u])=>[a,...sc(-1n,u)];
for(let i=1n;i<=4096n;i++){
 const T=k=>(i*(k*k+3n)+k*k*k)%23n-11n;
 const q=[T(1n),T(2n),T(3n),T(4n)],v=[T(5n),T(6n),T(7n)],b=q.slice(1);
 const Q=dot(q,q),r=mul(mul(q,[0n,...v]),star(q));
 chk(r[0]===0n);
 const d=add(r.slice(1),sc(-Q,v)), bx=cross(b,v);
 chk(dot(d,d)===4n*Q*dot(bx,bx));
 const a=q[0], C=add(sc(a,bx),cross(b,bx));
 chk(d.every((x,k)=>x===2n*C[k]));
 const uu=dot(b,b),vv=dot(v,v),uv=dot(b,v);
 chk(uu*vv-uv*uv===dot(bx,bx));
 chk(uu+vv<=2n*(uu>vv?uu:vv));
}
for(const N of [5,8]){
 const key=x=>x.join(','),shift=(x,d,s)=>x.map((r,k)=>k===d?(r+s+N)%N:r);
 const inc=new Map();
 for(let x=0;x<N**4;x++){
  const v=Array.from({length:4},(_,d)=>Math.floor(x/N**d)%N);
  for(const j of [2,3]) for(const a of [-1,1]) for(const b of [-1,1]){
   let w=v;
   for(const [d,s] of [[1,a],[j,b],[1,-a],[j,-b]]){
    const z=shift(w,d,s),id=key(s===1?w:z)+':'+d;
    inc.set(id,(inc.get(id)??0)+1);w=z;
   }
   chk(key(w)===key(v));
  }
 }
 for(const v of inc.values())chk(v<=16);
}
console.log(n+" exact quaternion, singular geometry and closed-leaf incidence checks");

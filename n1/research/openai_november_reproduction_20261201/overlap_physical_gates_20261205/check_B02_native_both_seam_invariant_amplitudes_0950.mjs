// Exact fixture: canonical side-two graph, linear chord readouts, AP incidence and total-degree costs.
// The native uniform reader and cut-law estimates are analytical, not consequences of this replay.
let count=0;
const check=x=>{if(!x)throw Error("check "+count);count++};
const edge=(x,a)=>3*x+a, step=(x,a)=>x^(1<<a);
const isP=e=>e===edge(step(0,0),0),isQ=e=>e===edge(step(0,1),1);
for(let a=0;a<2;a++){
 const es=[edge(0,a),edge(step(0,a),a)];
 check(es.reduce((n,e)=>n+isP(e),0)===1-a);
 check(es.reduce((n,e)=>n+isQ(e),0)===a);
 for(let v=0;v<8;v++){
  const grad=e=>+(step(Math.floor(e/3),e%3)===v)-+(Math.floor(e/3)===v);
  check(es.map(grad).reduce((x,y)=>x+y,0)===0);
 }
}
for(let T=4;T<=300;T+=2){
 const M=T/2, norm=x=>(x%T+T)%T, refl=x=>norm(1-x);
 const cutA=[0,1],cutB=[M,norm(1-M)];
 check(new Set([...cutA,...cutB]).size===4);
 for(const [l,r] of [cutA,cutB]){
  check(norm(l+1)===r); check(refl(l)===r&&refl(r)===l);
 }
 for(let t=1;t<M;t++)check(t!==cutA[0]&&t!==cutB[0]);
}
const fact=n=>{let p=1n;for(let i=2;i<=n;i++)p*=BigInt(i);return p};
const ch=(n,k)=>fact(n)/(fact(k)*fact(n-k));
for(let m=1;m<=16;m++){
 for(let d=1;d<=6;d++){
  let a=0n;for(let k=0;k<m;k++)a+=ch(k+d-1,d-1);
  check(a===ch(m+d-1,d));
 }
 for(let k=0;k<m;k++)for(let l=0;k+l<m;l++)
  for(const a of [1,2])for(const b of [1,2])
   check(fact(2*k+a)*fact(2*l+b)<=fact(2*m+2));
}
console.log(count+" exact cycle, AP cut, dimension and factorial checks");

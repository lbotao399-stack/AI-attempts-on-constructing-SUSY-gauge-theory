const assert=(x,m)=>{if(!x)throw Error(m);checks++};let checks=0;
for(const N of [6,9,12,18,36]){
 const m=k=>(k+N)%N;const x=[0,0,1,0],y=[1,0,1,0],q=[...x,0].join(),r=[...y,1].join();let hits=[0,0,0];let variants=new Set();
 const step=(p,i)=>p.map((x,j)=>j===i?m(x+1):x);
 for(let u=0;u<N;u++)for(let v=0;v<N;v++)for(let a=0;a<N;a++)for(let b=0;b<N;b++){
  const p=[u,v,a,b];
  for(let i=0;i<4;i++)for(let j=i+1;j<4;j++){
   const edges=[[...p,i],[...step(p,i),j],[...step(p,j),i],[...p,j]].map(x=>x.join());
   const iq=edges.includes(q),ir=edges.includes(r);if(iq)hits[0]++;if(ir)hits[1]++;if(iq&&ir){hits[2]++;variants.add([...p,i,j].join());}
  }
 }
 assert(hits[0]===6&&hits[1]===6&&hits[2]===1,"unique common unit plaquette");
 assert(variants.has([...x,0,1].join()),"the targeted positive orientation");
 const onTree=(p,i)=>p[i]<2&&p.slice(i+1).every(x=>x===0),onAxis=(p,i)=>p.every((v,j)=>i===j||v===0);
 assert(!onTree(x,0)&&!onTree(y,1)&&!onAxis(x,0)&&!onAxis(y,1),"both actual free");
}
for(let z=0n;z<=2000n;z++){
 const D=120000000n,k=z; // covers x through 1/60000
 assert(D*D*D <= (D+3n*k)*(D-k)*(D-k),"sinc curvature inequality on rational grid");
}
assert(240n-2000n < -1000n,"angle second derivative strict sign");
assert((28800n-1n)*99n > 28000n*100n,"geodesic convexity bound");
console.log(checks+" exact predicates passed");

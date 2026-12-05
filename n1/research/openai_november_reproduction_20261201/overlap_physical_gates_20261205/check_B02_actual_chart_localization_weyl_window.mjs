const counts={ribbons:0,absorb:0};
for(let a=-2;a<=2;a++)for(let b=-2;b<=2;b++)for(let c=-2;c<=2;c++)for(let d=-2;d<=2;d++)for(let i=0;i<4;i++)for(const sign of [-1,1]){
  const x=[a,b,c,d],y=x.map((v,k)=>v+(i===k?sign:0));
  const axis=v=>v.flatMap((z,k)=>Array(Math.abs(z)).fill(Math.sign(z)*(k+1)));
  const reduce=w=>{const p=[];for(const z of w){if(p.at(-1)===-z)p.pop();else p.push(z);}return p;};
  const w=axis(x);w.push(sign*(i+1));let n=0;
  for(let j=w.length-2;j>=0&&Math.abs(w[j])>i+1;j--){[w[j],w[j+1]]=[w[j+1],w[j]];n++;}
  if(JSON.stringify(reduce(w))!==JSON.stringify(axis(y))||n!==x.slice(i+1).reduce((s,v)=>s+Math.abs(v),0))throw Error("ribbon");
  counts.ribbons++;
}
for(let v=0;v<=100;v++)for(let k=0;k<=100;k++){
  if(2*(3*v+2*k)**2>36*v*v+16*k*k)throw Error("absorb");
  counts.absorb++;
}
console.log(JSON.stringify(counts));

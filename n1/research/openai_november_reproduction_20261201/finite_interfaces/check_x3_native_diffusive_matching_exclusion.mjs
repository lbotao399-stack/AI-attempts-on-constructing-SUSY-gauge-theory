
const rat=(n,d=1)=>[BigInt(n),BigInt(d)], add=([a,b],[c,d])=>[a*d+b*c,b*d], mul=([a,b],[c,d])=>[a*c,b*d], inv=([a,b])=>[b,a], cmp=([a,b],[c,d])=>a*d-b*c;
let seed=9173, count=0;
const r=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>3);
const p=(a,n)=>[a[0]**BigInt(n),a[1]**BigInt(n)];
for(let m=0;m<26;m++){
 const u=new Map([[0,1n]]);
 let q=u;
 for(let t=0;t<m;t++){const next=new Map();for(const [j,b] of q) for(const [k,c] of [[-1,1n],[0,6n],[1,1n]]) next.set(j+k,(next.get(j+k)??0n)+b*c);q=next;}
 for(let d=2;d<13;d++)for(let a=1;a<6;a++){
  const y=rat(d+a,d),ym=inv(y),base=add(rat(6,8),mul(rat(1,8),add(y,ym))), mg=p(base,m);
  let ex=rat(0),per=rat(0),z=rat(0);
  for(const [j,n] of q){
   const w=rat(n,8n**BigInt(m)),dist=Math.min(Math.abs(j)%31,31-(Math.abs(j)%31));
   ex=add(ex,mul(w,p(y,Math.abs(j))));per=add(per,mul(w,p(y,dist)));z=add(z,mul(w,p(j<0?ym:y,Math.abs(j))));
  }
  if(cmp(mg,z)!==0n||cmp(per,ex)>0n||cmp(ex,mul(rat(2),mg))>0n)throw Error('covariant heat scalar exponential majorant');
  count+=3;
 }
}
const dist=(a,b,N)=>{const d=Math.abs(a-b);return Math.min(d,N-d)};
for(let i=0;i<5000;i++){
 const labels=2*(1+r()%3),N=120,step=N/labels;
 const a=[],x=[],j=[];
 for(let l=0;l<labels;l++){
  const n=1+2*(r()%3);for(let p=0;p<n;p++){a.push(l*step+(r()%3));x.push(r()%N);j.push(l);}
 }
 const inds=x.map((_,k)=>k);for(let k=inds.length-1;k>0;k--){const l=r()%(k+1);[inds[k],inds[l]]=[inds[l],inds[k]];}
 let edges=0,cost=0;
 for(let k=0;k<inds.length;k+=2){const [f,g]=inds.slice(k,k+2);edges+=j[f]!==j[g];cost+=dist(x[f],x[g],N);}
 if(edges<labels/2||cost<step*labels/2-labels-x.reduce((z,y,k)=>z+dist(y,a[k],N),0))throw Error('transport crossing inequality');
 count+=2;
}
console.log(count+" exact discrete path, periodic displacement and multi-odd matching comparisons");

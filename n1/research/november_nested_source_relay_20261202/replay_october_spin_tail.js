// Exact finite checks of the topological cancellation for spin-twisted atoms.
const ok=(x,m)=>{if(!x)throw Error(m)};
let shortSupports=0, framedEdges=0, loops=0, nontrivial=0;
for(const n of [3,4]){
 const V=n*n, edges=Array.from({length:V},()=>[]);
 for(let u=0;u<V;u++){
  const x=u%n,y=(u-x)/n;
  for(const [dx,dy] of [[1,0],[0,1]]){
   const v=((y+dy)%n)*n+((x+dx)%n);
   const sign=x+dx===n||y+dy===n?-1:1;
   edges[u].push([v,sign]);edges[v].push([u,sign]);
  }
 }
 for(let support=1;support<(1<<V);support++){
  const w=support.toString(2).replaceAll("0","").length;
  if(w>=n)continue;
  let root=0;while(!(support&(1<<root)))root++;
  const queue=[root], h=new Int8Array(V);h[root]=1;
  for(let i=0;i<queue.length;i++){
   const u=queue[i];for(const [v,t] of edges[u])if(support&(1<<v)){
    const hv=t*h[u];
    if(!h[v]){h[v]=hv;queue.push(v);}
    else ok(h[v]===hv,"short support contains nontrivial relative cocycle");
    framedEdges++;
   }
  }
  if(queue.length===w)shortSupports++;
 }
 for(let root=0;root<V;root++){
  let P=new Array(V).fill(0n),T=new Array(V).fill(0n);P[root]=T[root]=1n;
  for(let k=1;k<=n+1;k++){
   const NP=new Array(V).fill(0n), NT=new Array(V).fill(0n);
   for(let u=0;u<V;u++)for(const [v,t] of edges[u]){
    NP[v]+=P[u];NT[v]+=BigInt(t)*T[u];
   }
   P=NP;T=NT;
   if(k<n){ok(P[root]===T[root],"a short closed coefficient sees a twist");loops++;}
   if(k===n){ok(P[root]-T[root]===8n,"first winding images must appear at n");
     nontrivial++;}
  }
 }
}
const receipt=[shortSupports,framedEdges,loops,nontrivial];
if(typeof console!=="undefined")console.log(receipt);

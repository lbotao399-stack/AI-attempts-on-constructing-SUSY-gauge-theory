// Exact periodic plaquette incidence, private edge packing, and weighted chart checks.
const ids=n=>Array.from({length:n},(_,i)=>i);let tests=0;
function check(v,s){if(!v)throw Error(s);tests++;}
for(const N of [3,4,5,6,8]){
 const V=N**4,ix=ids(V),d=ids(4),coords=n=>d.map(j=>Math.floor(n/N**j)%N), ord=x=>d.reduce((a,j)=>a+x[j]*N**j,0), aa=ix.map(coords);
 const shift=(x,j,k)=>ord(aa[x].map((a,i)=>i===j?(a+k+N)%N:a));
 const edge=(x,i)=>4*x+i,pla=(x,i,j)=>[edge(x,i),edge(x,j),edge(shift(x,i,1),j),edge(shift(x,j,1),i)];
 const inc=ids(4*V).fill(0);let total=0;
 const bw=ids(4*V).map(i=>(17*i*i+79*i+11)%43);
 for(const x of ix)for(const i of d)for(const j of d)if(i<j)
 for(const e of pla(x,i,j)){inc[e]++;total+=bw[e];}
 const w=bw.reduce((x,y)=>x+y,0);
 check(total===6*w,"total incidence");
 for(const a of inc)check(a===6,"uniform edge incidence");
 for(const i of d)for(const j of d)if(i<j)for(let seed=0;seed<10;seed++){
  const S=ix.filter(x=>((17*x*x+13*x+seed*55)%77)<38+seed);const good=new Set(S),out=[];
  for(const x of S)if(good.has(x)){out.push(x);good.delete(x);good.delete(shift(x,j,-1));good.delete(shift(x,j,1));}
  check(out.length*3>=S.length,"degree-two packing");
  const mp=new Map();for(const x of out)for(const e of pla(x,i,j))mp.set(e,(mp.get(e)||0)+1);
  for(const x of out)check(mp.get(edge(x,i))===1,"exclusive private link");
 }
 // Whole convolution check only on small sizes; directional links are summed before convolution.
 if(N<=5){
  const B=ix.map(x=>BigInt(d.reduce((s,i)=>s+bw[edge(x,i)],0))),den=BigInt(Math.floor(N/2)+1)**3n;
  const cm=ids(Math.floor(N/2)+1).reduce((u,i)=>u*(BigInt(i)+1n)**3n,1n);
  const dist=(x,y)=>Math.max(...d.map(i=>{const a=Math.abs(aa[x][i]-aa[y][i]);return Math.min(a,N-a);}));
  const g=Array.from({length:Math.floor(N/2)+1},(_,i)=>cm/(BigInt(i)+1n)**3n);
  let max=0n,s=0n,G=0n;
  for(const y of ix)G+=g[dist(0,y)];
  for(const x of ix){let t=0n;for(const q of ix)t+=B[q]*g[dist(x,q)];if(t>max)max=t;s+=t;}
  check(s===G*BigInt(w),"convolution mean");
  check(max*den>=BigInt(w)*cm,"minimum kernel mass");
 }
}
console.log({checks:tests,volumes:[81,256,625,1296,4096]});

// Exact lattice geometry and nonabelian triangular-ratio replay. Not a physical integral.
let n=0;
const check=x=>{if(!x)throw Error("failure "+n);n++};
for(let A=1;A<=4;A++)for(let B=1;B<=4;B++)for(let C=1;C<=4;C++)for(let D=1;D<=4;D++){
 const x=[A,B,C,D];
 for(let mu=0;mu<4;mu++){
  const w=x.flatMap((p,j)=>Array(p).fill(j));w.push(mu);
  let swaps=0;
  for(let i=w.length-1;i>0&&w[i-1]>w[i];i--){[w[i-1],w[i]]=[w[i],w[i-1]];swaps++;}
  check(w.every((a,i)=>i===0||w[i-1]<=a));
  check(swaps===x.slice(mu+1).reduce((a,b)=>a+b,0));
  check(w.filter(a=>a===mu).length===x[mu]+1);
 }
}
const G=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const comp=(a,b)=>G.findIndex(c=>c.every((v,j)=>v===G[a][G[b][j]]));
const inv=a=>G.findIndex((_,b)=>comp(a,b)===0);
const enumerate=(k,p,f)=>{if(k===0){f(p);return}for(let j=0;j<6;j++)enumerate(k-1,[...p,j],f);};
for(let k=2;k<=5;k++){
 const image=new Set;
 enumerate(k,[],u=>{
  const r=[u[0],...u.slice(1).map((a,j)=>comp(a,inv(u[j])))];
  const z=[r[0]];for(let j=1;j<k;j++)z.push(comp(r[j],z[j-1]));
  check(z.every((x,i)=>x===u[i]));image.add(r.join(""));
 });
 check(image.size===6**k);
}
for(let N=2;N<=16;N++)for(let T=4;T<=26;T+=2){
 const V=N**3*T;
 check(4*V-(V-1)===3*V+1);
 check(3*(T-1)*N**3===3*(V-N**3));
 check((3*V+1)-3*(T-1)*N**3===3*N**3+1);
}
console.log(n+" exact ordered-tree, nonabelian ratio, and dimension checks");

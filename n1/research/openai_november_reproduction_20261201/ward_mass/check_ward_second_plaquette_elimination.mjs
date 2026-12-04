const mu=[0,0,3,2,1,3,1,2,2,1,3,1,2,3,0,0];
function graph(N){
 const V=N**4,coords=[],s=[];
 for(let i=0;i<V;i++){let k=i;const x=[];for(let a=0;a<4;a++){x.push(k%N);k=Math.floor(k/N);}coords.push(x);const n=x.reduce((s,z,a)=>s+((z%2)<<a),0);s[4*i+mu[n]]=true;}
 const idx=x=>x.reduceRight((s,z)=>s*N+z,0), step=(x,a)=>{const y=x.slice();y[a]=(y[a]+1)%N;return y};
 const around=new Map();for(let i=0;i<4*V;i++)if(s[i])around.set(i,[]);
 const owners=new Map();for(let i=0;i<4*V;i++)if(!s[i])owners.set(i,[]);
 for(let i=0;i<V;i++)for(let a=0;a<4;a++)for(let b=a+1;b<4;b++){
 const x=coords[i],edges=[4*i+a,4*i+b,4*idx(step(x,a))+b,4*idx(step(x,b))+a];
 const w=edges.filter(j=>s[j]);if(w.length!==1)throw Error('cover');const e=w[0];for(const j of edges)if(j!==e){around.get(e).push(j);owners.get(j).push(e);}
 }
 for(const l of around.values())if(new Set(l).size!==18)throw Error('first support');
 for(const l of owners.values())if(new Set(l).size!==6)throw Error('second supports');
 return {around,owners,coords};
}

const packed=new Set([43,74,80,119,169,177,212,227,256,267,284,295,365,387,408,438,509,535,559,589,610,629,650,663,682,703,754,779,780,803,857,869,895,927,1013,1023]);
for(const N of [4,8,12]){
 const g=graph(N), n=N/4;let used=0,hits=0;
 const key=i=>4*g.coords[Math.floor(i/4)].reduceRight((s,z)=>4*s+z%4,0)+(i%4);
 const seeded=new Set([...g.owners.keys()].filter(i=>packed.has(key(i))));
 for(const x of g.around.values()){
   const k=x.filter(i=>seeded.has(i)).length;
   if(k>1)throw Error("second-stage conflict");
   hits+=k;
 }
 for(const i of seeded)if(g.owners.get(i).length===6)used++;
 if(used!==36*n**4||hits!==6*used)throw Error("packing density");
 console.log({N,used,claimedFirstFactors:hits,firstLinks:g.around.size});
}

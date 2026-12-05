// Exact integer native coordinate-tree incidence replay. Run: node file.js
function ok(x,msg){if(!x)throw Error(msg);}
function vector(i,d,b){return Array.from({length:d},()=>{let t=i%b;i=(i-t)/b;return t;});}
function id(x,b){let t=0;for(let a=x.length-1;a>=0;a--)t=t*b+x[a];return t;}
function path(x,b){
  if(b===1)return [x.slice()];
  const k=b/3, root=x.map(z=>k*Math.floor(z/k)), p=Array(x.length).fill(0), res=[p.slice()];
  for(let i=0;i<p.length;i++)while(p[i]<root[i]){p[i]++;res.push(p.slice());}
  return res.concat(path(x.map((z,j)=>z-root[j]),k).slice(1).map(y=>y.map((v,j)=>v+root[j])));
}
let cases=0,vertices=0;
for(const [d,b] of [[2,3],[2,9],[2,27],[3,3],[3,9],[4,3],[4,9]]){
  const V=b**d,parent=Array(V).fill(-1),occ=Array(V).fill(0),pairs=new Map();
  const ex=1,ey=b;
  let total=0,total2=0;
  for(let i=0;i<V;i++){
    const x=vector(i,d,b),p=path(x,b),E=[];
    ok(id(p.at(-1),b)===i && p.length-1===x.reduce((u,v)=>u+v,0),"path endpoints/monotone length");
    for(let a=1;a<p.length;a++){
      const u=id(p[a-1],b),v=id(p[a],b);
      ok(parent[v]===-1||parent[v]===u,"two parents in nested fine tree");
      parent[v]=u;occ[v]++;E.push(v);
    }
    ok(!(E.includes(ex)&&E.includes(ey)),"incomparable first-axis branches");
    total+=E.length;total2+=E.length*(E.length-1)/2;
    // Pair incidence only for small fixtures; larger ones still check first budget.
    if(V<=1000)for(let a=0;a<E.length;a++)for(let c=a+1;c<E.length;c++){
      const k=E[a]*V+E[c];pairs.set(k,(pairs.get(k)||0)+1);
    }
  }
  ok(parent[0]===-1&&parent.slice(1).every(p=>p>=0),"spanning tree");
  ok(occ.reduce((a,b)=>a+b,0)===total&&2*total===d*(b-1)*V,"exact rooted first budget");
  if(V<=1000){
    let tot=0;for(const [k,count] of pairs){ok(occ[k%V]===count,"chain descendants");tot+=count;}
    ok(tot===total2,"exact rooted pair budget");
  }
  cases++;vertices+=V;
}
console.log("exact nested ratio-three tree and rooted incidence",cases,vertices);

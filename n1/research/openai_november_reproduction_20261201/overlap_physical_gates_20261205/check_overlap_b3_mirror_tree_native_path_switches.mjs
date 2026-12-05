const range=[0,1,2], product=(a,b)=>a.flatMap(x=>b.map(y=>x.concat([y])));
const endpoints=range.reduce?Array.from({length:4},()=>range).reduce(product,[[]]):[];
let total=0,maxswap=0,maxbase=0;
for(const end of endpoints){
 const ref=end.flatMap((x,j)=>Array(x).fill(j+1));
 const path=[1,1,2,2,3,3,4,4].concat(end.flatMap((x,j)=>Array(2-x).fill(-j-1)));
 function chk(s){let p=[0,0,0,0];for(const e of s){p[Math.abs(e)-1]+=Math.sign(e);if(p.some(x=>x<0||x>2))throw Error('left native cube');}if(p.some((x,j)=>x!==end[j]))throw Error('endpoint');}
 chk(path);let swaps=0;
 for(let t=1;t<path.length;t++)for(let u=t;u>0&&Math.abs(path[u-1])>Math.abs(path[u]);u--){
  [path[u-1],path[u]]=[path[u],path[u-1]];chk(path);swaps++;
 }
 for(let t=0;t+1<path.length;){if(path[t]===-path[t+1]){path.splice(t,2);chk(path);t=Math.max(t-1,0);}else t++;}
 if(path.length!==ref.length||path.some((v,j)=>v!==ref[j]))throw Error('not original path');
 total++;maxswap=Math.max(maxswap,swaps);maxbase=Math.max(maxbase,ref.length);
}
console.log(total+" exact actual b3 root-to-mirror path reductions, max "+maxswap+" unit plaquette switches, original path max "+maxbase);

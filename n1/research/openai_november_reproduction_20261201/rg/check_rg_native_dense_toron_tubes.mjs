// Arithmetic shell and local color checks only; not a gauge-integral computation.
const gcd=(a,b)=>b?gcd(b,a%b):a, lcm=(a,b)=>a*b/gcd(a,b);
let pairChecks=0,treeChecks=0,traceChecks=0;
for(const N of [4,5,6,8]){
const v=N**4;
const coord=Array.from({length:v},(_,j)=>Array.from({length:4},()=>{const x=j%N;j=Math.floor(j/N);return x;}));
const id=x=>x[0]+N*(x[1]+N*(x[2]+N*x[3]));
const d=z=>Math.max(...z.map(q=>Math.min(q,N-q)));
const d2=(x,y)=>d(x.map((q,k)=>(q-y[k]+N)%N));
const den=Array.from({length:1+Math.floor(N/2)},(_,j)=>BigInt((1+j)**3)).reduce(lcm,1n);
const k=coord.map(x=>den/BigInt((1+d(x))**3)), mass=k.reduce((a,b)=>a+b,0n);
for(const x of coord){let sum=0n;for(let i=0;i<v;i++){let second=den/BigInt((1+d2(x,coord[i]))**3);sum+=k[i]*second; pairChecks++;}
 if(sum>16n*mass*k[id(x)])throw Error("max-metric convolution");
}
for(let direction=1;direction<4;direction++){
 const seen=new Set([0]), stack=[0];
 for(let j=0;j<stack.length;j++)for(let a=0;a<4;a++)for(const s of [-1,1]){
  const x=coord[stack[j]].slice();
  if(a===direction&&((s===1&&x[a]===N-1)||(s===-1&&x[a]===0)))continue;
  x[a]=(x[a]+s+N)%N; const p=id(x); if(!seen.has(p)){seen.add(p);stack.push(p);treeChecks++;}
 }
 if(seen.size!==v)throw Error("twist seam disconnects tree chart");
}
}
for(const signs of [[1,1,1],[-1,-1,1]])for(let a=-3;a<=3;a++)for(let b=-3;b<=3;b++)for(let c=-3;c<=3;c++){
 const skew=[[0,-a,-b],[a,0,-c],[b,c,0]];
 let tr=signs.reduce((t,z,i)=>t+z*skew[i][i]*(i+1),0);
 if(tr)throw Error("first variation under diagonal color trace");
 traceChecks++;
}
console.log({pairChecks,treeChecks,traceChecks});

// At a=(1,0,0,0), return the value, gradient and sphere Laplacian of a monomial.
const v=e=>e.slice(1).every(n=>n===0)?1:0;
const ge=(e,i)=>e.slice(1).every((n,j)=>n===(i===j?1:0))?1:0;
const lap=e=>{const a=e.slice(1);return a.every(n=>n===0)?-3*e[0]:a.some(n=>n===2)&&a.reduce((s,n)=>s+n,0)===2?2:0;};
const unit=(e,i)=>e.map((n,j)=>n+(i===j?1:0));
const L=(e,i)=>lap(unit(e,i))-(i===0?lap(e):0); // Δ[(q_i−a_i) monomial]
const pred=(e,i)=>i===0?-3*v(e):2*ge(e,i-1);
const all=[];
for(let a=0;a<=4;a++)for(let b=0;b<=3;b++)for(let c=0;c<=3;c++)for(let d=0;d<=3;d++)all.push([a,b,c,d]);
let k=0;
for(const e of all) for(const i of [0,1,2,3]){if(L(e,i)!==pred(e,i))throw Error("sphere product rule");k++;}
let seed=9231;const rnd=()=>((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>5);
for(let t=0;t<16384;t++){
 const E=all[rnd()%all.length],F=all[rnd()%all.length];
 const a=Array.from({length:4},()=>Array.from({length:4},()=>rnd()%15-7));
 let direct=0, expanded=9*a[0][0]*v(E)*v(F);
 for(let i=0;i<4;i++)for(let j=0;j<4;j++)direct+=a[i][j]*L(E,i)*L(F,j);
 for(let i=1;i<4;i++){
  expanded-=6*a[i][0]*ge(E,i-1)*v(F)+6*a[0][i]*v(E)*ge(F,i-1);
  for(let j=1;j<4;j++)expanded+=4*a[i][j]*ge(E,i-1)*ge(F,j-1);
 }
 if(direct!==expanded)throw Error("two-petal coefficient");
 k++;
}
console.log(k+" exact sphere product and two-petal mixed Laplace comparisons");

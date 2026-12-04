import assert from 'node:assert/strict';
let checks=0; const ok=x=>{checks++;assert(x);}, eq=(a,b)=>{checks++;assert.deepStrictEqual(a,b);};
const N=4, D=4, n=N**D, dirs=[0,1,2,3], pKey=(x,i,j)=>x*16+i*4+j, eKey=(x,i)=>x*4+i;
const p=[], adj=new Map();
const step=(x,i)=>x%N**(i+1)>= (N-1)*N**i ? x-(N-1)*N**i : x+N**i;
for(let x=0;x<n;x++)for(let i=0;i<D;i++)for(let j=i+1;j<D;j++){
 const k=pKey(x,i,j), ee=[eKey(x,i),eKey(x,j),eKey(step(x,i),j),eKey(step(x,j),i)];p.push([k,ee]);
 for(const e of ee){if(!adj.has(e))adj.set(e,[]);adj.get(e).push(k);}
}
for(const [k,ee] of p){eq(ee.length,4);const nbr=new Set();
 for(const e of ee){eq(adj.get(e).length,6);for(const j of adj.get(e))if(j!==k){ok(!nbr.has(j));nbr.add(j);}}
 eq(nbr.size,20);
}
const sign=(x,i,j)=>i===0&&j===1&&x%N**2===0?1:0;
for(let x=0;x<n;x++)for(let i=0;i<D;i++)for(let j=i+1;j<D;j++)for(let k=j+1;k<D;k++)
 eq(sign(x,i,j)^sign(step(x,k),i,j)^sign(x,i,k)^sign(step(x,j),i,k)^sign(x,j,k)^sign(step(x,i),j,k),0);
for(let k=0;k<N**2;k++){let q=0;for(let x=0;x<N**2;x++)q^=sign(N**2*k+x,0,1);eq(q,1);}
const bn=36n, ten=10n;ok(6n*20n**8n*ten**13n*bn**4n < bn**16n*(bn**4n-400n));
// Toy polymer envelope: {A,B,C} allowed distinct singletons and disjoint A,C,
// but only empty and the joint A,C satisfy total zero flux. Their weights are
// odds 1/3, 2/5, 3/7. After canceling the COMMON independent-Poisson
// exponential, the admissible count weights are 1 and 1/7.
const rates=[[1n,3n],[2n,5n],[3n,7n]], den=3n*5n*7n;
let sum=0n, selected=0n;
for(let i=0;i<8;i++){
 const use=(j)=>Boolean(i>>j&1);if(use(1)&&(use(0)||use(2)))continue;
 const flux=Number(use(0))^Number(use(1))^Number(use(2));if(flux)continue;
 const num=rates.reduce((a,[v,w],j)=>a*(use(j)?v:w),1n);
 sum+=num;if(i===5)selected=num;
}
eq(sum,8n*den/7n);eq(selected,den/7n);eq(sum,8n*selected);
// Geometric walk envelope summands obey exactly the mean-B ratio.
for(let k=5n;k<40n;k++){
 const x=6n*bn**4n*20n**(2n*k-2n), y=6n*bn**4n*20n**(2n*k);
 eq(y,x*400n);
}
console.log(checks+' exact center-disintegration checks');

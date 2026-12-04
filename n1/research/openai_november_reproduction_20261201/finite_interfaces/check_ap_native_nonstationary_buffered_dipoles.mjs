import assert from "node:assert/strict";
const N=120;
const dist=(a,b)=>Math.min(Math.abs(a-b),N-Math.abs(a-b));
let checks=0, surviving=0;
for (let J=1;J<=3;J++) {
 const clock=[0,60,...Array.from({length:J},(_,j)=>12+28*j)];
 const all=Array.from({length:J},(_,i)=>i+2);
 for (let mask=0;mask<2**J;mask++) {
  const leg=[0,1,...all.flatMap((v,i)=>Array.from({length:((mask>>i)&1)?4:2},()=>v))];
  function visit(left,edges) {
   if(left.length) {
    const a=left[0];
    for(let j=1;j<left.length;j++)visit(left.slice(1,j).concat(left.slice(j+1)),[...edges,[a,left[j]]]);
    return;
   }
   const E=edges.filter(([a,b])=>a!==b), A=all.filter(j=>E.some(edge=>edge.includes(j))), s=A.length;
   for(const j of A){const d=E.filter(e=>e.includes(j)).length;assert.ok(d>=2&&d%2===0);checks++;}
   const direct=E.some(e=>e[0]===0&&e[1]===1);
   const dp=E.filter(e=>e.some(a=>a<2));
   if(direct){assert.equal(dp.length,1);checks++;return;}
   assert.equal(dp.length,2);assert.ok(dp.every(e=>e.some(j=>j>=2)));assert.ok(E.length>=s+1);checks+=3;surviving++;
   if(s===1) {
    assert.ok(dp.some(([a,b])=>dist(clock[a],clock[b])>=30));
    checks++;
   } else {
    const adj=Array.from({length:J+2},()=>[]);
    for(const [a,b] of E){adj[a].push(b);adj[b].push(a);}
    const queue=[[0]]; let found=null;
    while(queue.length){const p=queue.shift();if(p.at(-1)===1){found=p;break;}for(const a of adj[p.at(-1)])if(!p.includes(a))queue.push([...p,a]);}
    assert.ok(found&&found.length<=s+2);
    assert.ok(found.slice(1).some((b,j)=>dist(clock[b],clock[found[j]])*(s+1)>=60));
    checks+=2;
   }
  }
  visit(leg,[]);
 }
}
for(let j=1n;j<25n;j++)for(let h=2n;h<50n;h++){
 const n=j*h;
 // J N^-4 h^-4 / N^-5 = J^5/N^3.
 assert.equal(j*n*n**3n,j**5n*h**4n);
 // N^-3 h^-2 (J h^-3)^2 / N^-5 = J^10/N^6.
 assert.equal(n**8n*j**2n,j**10n*h**8n);
 checks+=2;
}
console.log({checks,surviving});

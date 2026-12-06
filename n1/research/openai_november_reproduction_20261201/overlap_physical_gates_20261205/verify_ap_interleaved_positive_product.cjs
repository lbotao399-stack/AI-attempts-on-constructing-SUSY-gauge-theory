// Exact finite noncommuting group replay of interleaved bridge and positive block bounds.
const ps=[[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const ix=p=>ps.findIndex(q=>p.every((v,i)=>q[i]===v));
const prod=ps.map(a=>ps.map(b=>ix(b.map(i=>a[i])))); 
function conv(a,b){const c=Array(6).fill(0n);for(let i=0;i<6;i++)for(let j=0;j<6;j++)c[prod[i][j]]+=a[i]*b[j];return c;}
const delta=i=>ps.map((_,j)=>BigInt(i===j)),sum=a=>a.reduce((s,x)=>s+x,0n);
const central=[7n,1n,1n,1n,1n,1n]; 
let assertions=0;const ck=x=>{if(!x)throw Error('assertion '+assertions);assertions++};
for(let i=0;i<6;i++)ck(conv(central,delta(i)).every((v,j)=>v===conv(delta(i),central)[j]));
for(let rep=0;rep<18;rep++)for(let bits=0;bits<256;bits++){
 let x=delta(0),r=delta(0),p=delta(0),m=0n;
 for(let i=0;i<8;i++){
  const shift=delta((rep*7+i*5+i*i)%6);
  if((bits&(1<<i))===0){x=conv(x,shift);p=conv(p,shift);continue}
  x=conv(x,conv(shift,central));p=conv(p,shift);r=conv(r,central);m++;
 }
 const expected=conv(p,r),dn=12n**m;
 ck(sum(x)===dn);ck(x.every((v,j)=>v===expected[j]));
 ck(x.every(v=>{let z=6n*v-dn;if(z<0n)z=-z;return z<=5n*6n**m}));
}
for(let rep=0;rep<30;rep++){
 let x=delta(0),n=0n;
 for(let i=0;i<13;i++){
   if(((rep+i)%5)===0){x=conv(x,delta((i*i+rep)%6));continue}
   // q=(1/6)g+(5/6)h with g a shift of central/12. Counts sum 72.
   const g=conv(delta((i+rep)%6),central),h=delta((i*i+2*rep)%6);
   x=conv(x,g.map((v,j)=>v+60n*h[j]));n++;
 }
 let dn=72n**n;ck(sum(x)===dn);
 ck(x.every(v=>{let z=6n*v-dn;if(z<0n)z=-z;return z<=5n*66n**n;}));
}
console.log(assertions+' exact interleaved and noncentral group-product checks');

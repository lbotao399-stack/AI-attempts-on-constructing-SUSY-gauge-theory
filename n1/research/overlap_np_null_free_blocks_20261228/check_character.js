// Exact proper signed SO(4) character ledger for the charge-two weight-four Y block.
const P=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)P.push([i,j]);
const ix=(i,j)=>P.findIndex(([a,b])=>a===i&&b===j);
const sign=p=>p.reduce((n,x,i)=>n*p.slice(i+1).reduce((m,y)=>m*(x>y?-1:1),1),1);
const perms=(a)=>a.length===0?[[]]:a.flatMap((v,i)=>perms(a.filter((_,j)=>j!==i)).map(p=>[v,...p]));
const rows=[];
for(const p of perms([0,1,2,3]))for(let mask=0;mask<16;mask++){
 let s=[0,1,2,3].map(i=>(mask>>i&1)?-1:1);
 if(sign(p)*s.reduce((a,b)=>a*b,1)!==1)continue;
 let v=p.reduce((z,k,i)=>z+(k===i?s[i]:0),0),tw=0,th=0;
 for(let k=0;k<6;k++){
  let [i,j]=P[k],a=p[i],b=p[j],c=s[i]*s[j]*(a<b?1:-1);
  if(a>b)[a,b]=[b,a];let l=ix(a,b);if(k===l)tw+=c;
  let [u,w]=[0,1,2,3].filter(x=>x!==a&&x!==b);
  if(ix(u,w)===k)th+=c*sign([a,b,u,w]);
 }
 if((tw+th)%2 ||(tw-th)%2)throw Error("Hodge trace");
 const L=(tw+th)/2, R=(tw-th)/2;
 rows.push([v,(L-1)*v,(R-1)*v]);
}
const dots=rows[0].map((_,i)=>rows[0].map((_,j)=>rows.reduce((z,r)=>z+r[i]*r[j],0)));
if(rows.length!==192||JSON.stringify(dots)!==JSON.stringify([[192,0,0],[0,192,192],[0,192,192]]))throw Error("character Gram");
console.log("elements",rows.length,"Gram",JSON.stringify(dots.map(r=>r.map(x=>x/192))));
console.log("vector orthogonal; YL/YR equivalent irreducibles PASS");

const census={};for(const row of rows){const key=row.join(",");census[key]=(census[key]||0)+1;}
const expected={"4,8,8":1,"-4,-8,-8":1,"2,0,0":12,"-2,0,0":12,"1,-1,-1":32,"-1,1,1":32,"0,0,0":102};
if(Object.keys(census).length!==Object.keys(expected).length||Object.entries(expected).some(([k,v])=>census[k]!==v))throw Error("sparse character census");
console.log("Sparse census",JSON.stringify(census),"PASS");

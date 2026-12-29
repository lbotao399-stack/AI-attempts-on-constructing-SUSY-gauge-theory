const perms=(a)=>a.length===0?[[]]:a.flatMap((x,i)=>perms(a.slice(0,i).concat(a.slice(i+1))).map(p=>[x,...p]));
const parity=p=>((p.reduce((s,x,i)=>s+p.slice(i+1).filter(y=>y<x).length,0)&1)?-1:1)
let pairs=[];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)pairs.push([i,j])
const eps=p=>new Set(p).size===4?parity(p):0
const mm=(A,B)=>A.map(r=>B[0].map((_,j)=>r.reduce((s,x,k)=>s+x*B[k][j],0)));
const tr=A=>A.reduce((s,row,i)=>s+row[i],0);
const st=pairs.map(([i,j])=>pairs.map(([k,l])=>eps([i,j,k,l])));
let sums=[0,0,0,0,0],classes={};
for(let p of perms([0,1,2,3]))for(let m=0;m<16;m++){
 let s=p.map((_,i)=>((m>>i)&1)?-1:1);
 if(parity(p)*s.reduce((a,b)=>a*b,1)!==1)continue;
 let R=p.map((_,i)=>p.map((x,j)=>x===i?s[j]:0));
 let L=pairs.map(([i,j])=>pairs.map(([k,l])=>R[i][k]*R[j][l]-R[i][l]*R[j][k]));
 const tp=(L)=>(tr(L)+tr(mm(st,L)))/2;
 let q=tp(L),q2=tp(mm(L,L)),ch=(q*q+q2)/2-1, v=tr(R);
 sums[0]++;sums[1]+=ch;sums[2]+=ch*v;sums[3]+=ch*v*v;sums[4]+=ch*ch;
 let k=[ch,v].join(",");classes[k]=(classes[k]||0)+1;
}
if(JSON.stringify(sums)!=="[192,0,0,0,384]") throw Error("character check failed");
console.log(JSON.stringify({sums,multiplicities:sums.slice(1).map(x=>x/sums[0]),classes}));
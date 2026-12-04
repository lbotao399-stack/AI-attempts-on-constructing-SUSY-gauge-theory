const ns=36,key=a=>a.join(','),origin=[ns-1,0,0,0],axis={t:1,x:2,y:3,z:4};
const mod=n=>(n+ns)%ns;
const same=(x,y)=>x.every((v,i)=>v===y[i]);
const st=(x,d)=>x.map((v,i)=>i===Math.abs(d)-1?mod(v+(d>0?1:-1)):v);
function count(x,path){let a=x.slice(),k=0; for(const d of path){const b=st(a,d), tail=d>0?a:b;if(Math.abs(d)===1&&same(tail,origin))k+=d>0?1:-1;a=b;}if(!same(a,x))throw Error("nonclosed leaf");return k;}
const words=(a,b)=>[[a,b,-a,-b],[b,-a,-b,a],[-a,-b,a,b],[-b,a,b,-a]];
const one=(x,a,b)=>words(a,b).map(w=>count(x,w));
const expected=(t,s,i)=> t===0||t===ns-1 ? s.every((v,k)=>k===i-2||v===0)?(s[i-2]===1?1:s[i-2]===ns-1?-1:0):0 :0;
let tests=0,active=0;const rows=[];
for(let i=2;i<=4;i++)for(let t=0;t<ns;t++)for(let a of [0,1,2,ns-2,ns-1])for(let b of [0,1,2,ns-2,ns-1])for(let c of [0,1,2,ns-2,ns-1]){
 const site=[t,a,b,c],expl=one(site,1,i),sum=expl.reduce((p,k)=>p+k,0);
 if(expl.some(k=>Math.abs(k)>1)||sum!==expected(t,[a,b,c],i))throw Error("literal clover support/sign");
 if(t===ns-1&&(expl[1]!==0||expl[2]!==0))throw Error("future versus past at seam start");
 if(t===0&&(expl[0]!==0||expl[3]!==0))throw Error("future versus past at seam end");
 if(sum!==0){active++;rows.push({site,i,expl});}tests+=4;
}
if(active!==12)throw Error("support counting");
for(let a=2;a<=4;a++)for(let b=a+1;b<=4;b++)for(let t=0;t<ns;t++)if(one([t,0,0,0],a,b).some(q=>q!==0))throw Error("magnetic support");
for(let o=0;o<ns;o++)for(const h of [11,12,13]){
 let a=o===0||o===35, b=(mod(o+h)===0||mod(o+h)===35);
 if(a&&b)throw Error("clock support collision");tests++;
}
console.log(tests+" literal orientation/clock checks",JSON.stringify(rows));

let seed=8226; const rnd=()=>BigInt(((seed=(Math.imul(seed,1664525)+1013904223)>>>0)>>>8)%19)-9n;
let nt=0;for(let j=0;j<4096;j++){
 const v=[rnd(),rnd(),rnd()], dot=v.reduce((r,x)=>r+x*x,0n);
 const [a,b,c]=v,J=[[0n,-c,b],[c,0n,-a],[-b,a,0n]];
 const P=v.map((x,i)=>v.map((y,k)=>(i===k?dot:0n)-x*y));
 const mv=M=>M.map(r=>r.reduce((z,x,i)=>z+x*v[i],0n));
 if(mv(J).some(x=>x!==0n)||mv(P).some(x=>x!==0n))throw Error('neutral pin transversality');
 const x=1n-dot,Qv=v.map(z=>2n*z), D=(1n+dot)**2n;
 const JR=[[0n,-Qv[2],Qv[1]],[Qv[2],0n,-Qv[0]],[-Qv[1],Qv[0],0n]];
 const R=v.map((z,i)=>v.map((w,k)=>(i===k?D:0n)+2n*x*JR[i][k]+2n*JR[i].reduce((r,xx,m)=>r+xx*JR[m][k],0n)));
 if(mv(R).some((z,i)=>z!==D*v[i]))throw Error('covariant transport of seam axis');
 nt+=3;
}
console.log(nt+" exact neutral color/transport checks");


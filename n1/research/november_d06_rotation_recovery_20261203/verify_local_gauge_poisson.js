const assert=(b,m)=>{if(!b)throw Error(m)};
const e=i=>Array.from({length:4},(_,j)=>j===Math.abs(i)-1?Math.sign(i):0),plus=(a,b)=>a.map((x,i)=>x+b[i]),key=a=>a.join(',');
let labels=0,assigned=0,netPos=0,netNeg=0,margin=0,contact=0;
for(let a=1;a<=4;a++) {
 let cnt=0,sum=0,p=0,m=0;
 for(let s of [-4,-3,-2,-1,1,2,3,4])for(let t of [-4,-3,-2,-1,1,2,3,4])if(Math.abs(s)!==Math.abs(t))for(let r of [s,-s,t,-t]){
   if(Math.abs(r)!==a)continue;labels++;
   let x=[0,0,0,0],base=r>0?x:e(r),k=0,n=0;
   for(let l of [r,s,t,-s,-t,-r,t,s,-t,-s]){let y=plus(x,e(l));if(Math.abs(l)===a&&key(l>0?x:y)===key(base)){k+=Math.sign(l);n++;}x=y;}
   assert(!x.some(Boolean)&&n===3&&Math.abs(k)===1,'assigned geometry');cnt++;sum+=k*k;if(k>0)p++;else m++;
 }
 assert(cnt===48&&sum===48&&p===24&&m===24,'assigned count');assigned+=cnt;netPos+=p;netNeg+=m;
}
assert(3*(24-1)*5-48>48*5,'middle gradient');
assert(12-21/2>0,'cap drift');
for(let v=-8;v<=8;v++)for(let g=-8;g<=8;g++){assert(2*v*g-v*v<=g*g,'square');margin++;}
for(let F=-3;F<=3;F++)for(let b=-3;b<=3;b++)for(let T=-3;T<=3;T++)for(let O=-3;O<=3;O++){let d=(F-b+T)*O;assert((F-b)*O===d-T*O,'contact');contact++}
console.log({labels,assigned,netPos,netNeg,margin,contact})
